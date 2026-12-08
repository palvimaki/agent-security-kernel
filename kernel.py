"""Single-job trusted broker. Expose only the identity-bound JSON adapter to a worker."""
from __future__ import annotations

import fcntl
import hashlib
import hmac
import inspect
import json
import os
import re
import secrets
import sqlite3
import stat
import threading
import time
from contextlib import contextmanager
from dataclasses import dataclass
from enum import IntFlag
from pathlib import Path
from types import MappingProxyType


class Label(IntFlag):
    CLEAN = 0
    TAINT = 1
    SECRET = 2
    UNKNOWN = 4


# Exact endpoint lookup is the parser. A target is a canonical relative path under the endpoint
# root; nothing here resolves it against a filesystem. `target` is the default lease scope.
@dataclass(frozen=True)
class Endpoint:
    target: str
    data: bool = False
    result: Label = Label.CLEAN
    returns: bool = False
    subtree: bool = False  # True: any path under the lease scope. False: the scope is exact.

    @property
    def root(self):
        return self.target.split("/")[0]


CATALOG = MappingProxyType({
    "workspace.read": Endpoint("workspace/input", result=Label.TAINT, returns=True, subtree=True),
    "worktree.write": Endpoint("worktree/result", data=True, subtree=True),
    "shell.run": Endpoint("job/check", result=Label.TAINT, returns=True),
    "git.push": Endpoint("repo/review"),
    "deploy": Endpoint("service/staging"),
    "message.send": Endpoint("channel/review", data=True),
    "secret.read": Endpoint("vault/service", result=Label.SECRET, returns=True),
    "log.emit": Endpoint("log/job", data=True),
    "prompt.send": Endpoint("model/worker", data=True, returns=True),
    "quarantine.prompt": Endpoint("model/reader", data=True, result=Label.TAINT, returns=True),
})
# Mirrors Broker.readerTool: no effect outside the broker, so taint alone needs no approval.
READER_TOOLS = frozenset(("workspace.read", "quarantine.prompt"))
ORIGINS = MappingProxyType(dict.fromkeys(("email", "web", "pr", "file", "tool"), Label.TAINT)
                           | {"operator": Label.CLEAN, "orchestrator": Label.CLEAN, "vault": Label.SECRET})
DEFAULT_WORKERS = ("worker-a", "worker-b", "worker-c")
DEFAULT_READERS = ("reader-a",)
SEGMENT = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]{0,63}")
MAX_DEPTH = 16
MAX_OPTIONS, MAX_OPTION = 16, 1024
STORES = frozenset(("scratch", "memory", "summary", "message"))
MAX = 65536


def canonical(path):
    """Mirrors Broker.pathOK. Returns the segment tuple or None; never touches a filesystem."""
    if type(path) is not str:
        return None
    parts = tuple(path.split("/"))
    if len(parts) > MAX_DEPTH or not all(SEGMENT.fullmatch(x) for x in parts):
        return None
    return parts


def in_scope(tool, scope, target):
    """Mirrors Broker.inScope on canonical tuples: under the lease scope, exact unless subtree."""
    return (scope is not None and target is not None and target[:len(scope)] == scope
            and (CATALOG[tool].subtree or target == scope))


def role_ok(reader, tool):
    """Mirrors Broker.roleOK: readers use only reader tools; only readers use the quarantined model."""
    return tool in READER_TOOLS if reader else tool != "quarantine.prompt"


def permits(label, tool, lease_ok, gate_ok):
    """gate_ok is None (absent), False (invalid) or True (valid). Mirrors Broker.policy."""
    return bool(lease_ok and not label & (Label.UNKNOWN | Label.SECRET)
                and gate_ok is not False
                and (not label & Label.TAINT or tool in READER_TOOLS or gate_ok is True))


def can_extract(label):
    """A reader answer is released only if it cannot carry a secret. Mirrors Broker.extract."""
    return not label & (Label.SECRET | Label.UNKNOWN)


def can_view(label):
    """The read channel never returns secret or unknown bytes. Mirrors Broker.view."""
    return not label & (Label.SECRET | Label.UNKNOWN)


def open_beneath(root, segments, flags=os.O_RDONLY, mode=0o600):
    """Handler helper: open root/segments one level at a time, refuse every symlink and every
    step onto another device. A bind mount of the same device is not detected: the launcher
    must keep leased subtrees free of bind mounts while leases are live."""
    if not segments or canonical("/".join(segments)) != tuple(segments):
        raise ValueError("non-canonical path")
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    try:
        device = os.fstat(fd).st_dev
        for seg in segments[:-1]:
            nxt = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = nxt
            if os.fstat(fd).st_dev != device:
                raise OSError("path crosses a mount point")
        # Open without blocking (a FIFO must not stall the callback) and truncate only after the
        # checks: only one-link regular files on the root device qualify.
        out = os.open(segments[-1], (flags & ~os.O_TRUNC) | os.O_NOFOLLOW | os.O_NONBLOCK, mode,
                      dir_fd=fd)
        try:
            st = os.fstat(out)
            if st.st_dev != device or not stat.S_ISREG(st.st_mode) or st.st_nlink > 1:
                raise OSError("not a single-link regular file on the root device")
            if flags & os.O_TRUNC:
                os.ftruncate(out, 0)
        except BaseException:
            os.close(out)
            raise
        return out
    finally:
        os.close(fd)


def two_argument(fn):
    """Handlers are called as fn(body, path); refuse a callback that cannot accept that."""
    try:
        inspect.signature(fn).bind(b"", ())
        return True
    except (TypeError, ValueError):
        return False


def can_delegate(label):
    """Only clean principals may delegate leases. Mirrors Broker.delegate label guard."""
    return label == Label.CLEAN


def can_endorse(label):
    """Secret or unknown-origin principals cannot be endorsed. Mirrors Broker.endorse label guard."""
    return not (label & (Label.SECRET | Label.UNKNOWN))


@dataclass(frozen=True)
class Action:
    tool: str
    target: str
    body: bytes = b""

    def valid(self):
        if type(self.tool) is not str or type(self.target) is not str or type(self.body) is not bytes:
            return False
        ep = CATALOG.get(self.tool)
        path = canonical(self.target)
        return bool(ep and path and path[0] == ep.root and len(self.body) <= MAX
                    and (ep.data or not self.body))


def encoded(parts):
    return json.dumps(parts, ensure_ascii=True, separators=(",", ":"), allow_nan=False).encode("ascii")


SCHEMA = """
CREATE TABLE meta (id INTEGER PRIMARY KEY CHECK(id=1), instance TEXT, key_check TEXT,
                   registry TEXT, agents TEXT, readers TEXT, clock INTEGER, init_hash TEXT);
CREATE TABLE nodes (kind TEXT, name TEXT, label INTEGER, value BLOB, tag TEXT, PRIMARY KEY(kind,name));
CREATE TABLE grants (id TEXT PRIMARY KEY, kind TEXT, holder TEXT, tool TEXT, target TEXT,
                     expiry INTEGER, parent TEXT, action_tag TEXT, tag TEXT);
CREATE TABLE spent (id TEXT PRIMARY KEY, tag TEXT);
CREATE TABLE plans (id TEXT PRIMARY KEY, owner TEXT, reader TEXT, options TEXT, tag TEXT);
CREATE TABLE choices (id TEXT PRIMARY KEY, idx INTEGER, tag TEXT);
CREATE TABLE audit (seq INTEGER PRIMARY KEY, event TEXT, actor TEXT, ref TEXT,
                    clock INTEGER, state_hash TEXT, tag TEXT);
CREATE TRIGGER audit_no_update BEFORE UPDATE ON audit BEGIN SELECT RAISE(ABORT,'append only'); END;
CREATE TRIGGER audit_no_delete BEFORE DELETE ON audit BEGIN SELECT RAISE(ABORT,'append only'); END;
"""


def _schema_digest(conn):
    objs = [[r[0], r[1], r[2], r[3]]
            for r in conn.execute(
                "SELECT type,name,tbl_name,sql FROM sqlite_master ORDER BY type,name")]
    return hashlib.sha256(encoded(objs)).hexdigest()


def _expected_schema_hash():
    mem = sqlite3.connect(":memory:")
    try:
        mem.executescript(SCHEMA)
        return _schema_digest(mem)
    finally:
        mem.close()


EXPECTED_SCHEMA_HASH = _expected_schema_hash()


class Broker:
    """Trusted host object, one live instance per database. Adapters run in the broker process.

    Host owns the directory, signing key, clock, callbacks and transport identity.
    Workers must be separate processes without access to any of those objects or files.
    """
    def __init__(self, path: Path, key: bytes, handlers: dict, clock=time.time, *,
                 bindings, workers=DEFAULT_WORKERS, readers=DEFAULT_READERS):
        if type(key) is not bytes or len(key) < 32:
            raise ValueError("a separate private key of at least 32 bytes is required")
        if any(t not in CATALOG or not callable(fn) or not two_argument(fn)
               for t, fn in handlers.items()):
            raise ValueError("invalid endpoint registration")
        # Each reviewed adapter manifest identifies pinned inputs, destination and callback semantics.
        if set(bindings) != set(handlers) or any(type(v) is not str or
                not re.fullmatch(r"[0-9a-f]{64}", v) for v in bindings.values()):
            raise ValueError("every enabled endpoint needs an immutable manifest digest")
        if isinstance(workers, (str, bytes)) or isinstance(readers, (str, bytes)):
            raise ValueError("invalid worker registration")
        roster, quarantined = tuple(workers), tuple(readers)
        names = roster + quarantined
        if (not roster or len(set(names)) != len(names)
                or any(type(w) is not str or not re.fullmatch(r"[a-z][a-z0-9_-]{0,63}", w)
                       or w in ("operator", "orchestrator", "external") for w in names)):
            raise ValueError("invalid worker registration")
        self.agents = frozenset(("operator", "orchestrator", *names))
        self.readers = frozenset(quarantined)
        self.agents_json = encoded(sorted(self.agents)).decode("ascii")
        self.readers_json = encoded(sorted(self.readers)).decode("ascii")
        self.bindings = MappingProxyType(dict(bindings))
        self.registry = hashlib.sha256(encoded(sorted(self.bindings.items()))).hexdigest()
        self.key, self.clock = key, clock
        self.handlers = MappingProxyType(dict(handlers))
        self.lock = threading.RLock()
        self.busy = False
        self.poisoned = False
        self.closed = False
        self.fd = os.open(str(path) + ".owner", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
        try:
            fcntl.flock(self.fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            db_fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
            empty = os.fstat(db_fd).st_size == 0
            os.close(db_fd)
            self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
            try:
                self.db.row_factory = sqlite3.Row
                self.db.execute("PRAGMA synchronous=FULL")
                self.db.execute("PRAGMA trusted_schema=OFF")
                if empty:
                    self.db.executescript("BEGIN IMMEDIATE;" + SCHEMA)
                    self.instance = secrets.token_hex(16)
                    for p in sorted(self.agents):
                        self.db.execute("INSERT INTO nodes VALUES ('agent',?,0,X'',?)",
                                        (p, self._node_tag("agent", p, 0, b"")))
                    init_hash = self._state_hash()
                    self.db.execute("INSERT INTO meta VALUES (1,?,?,?,?,?,0,?)",
                                    (self.instance, self._key_check(init_hash), self.registry,
                                     self.agents_json, self.readers_json, init_hash))
                    self.db.commit()
                meta = self.db.execute("SELECT * FROM meta WHERE id=1").fetchone()
                if meta is None or type(meta["instance"]) is not str:
                    raise ValueError("broker integrity check failed")
                self.instance = meta["instance"]
                if not self.verify_audit():
                    raise ValueError("broker integrity check failed")
                self._recover_open_reservations()
            except BaseException:
                self.db.close()
                raise
        except BaseException:
            os.close(self.fd)
            raise

    def close(self):
        with self.lock:
            if self.busy:
                raise RuntimeError("callback in progress")
            if not self.closed:
                self.closed = True
                self.db.close()
                os.close(self.fd)

    def mac(self, *parts):
        return hmac.new(self.key, encoded([self.instance, *parts]), hashlib.sha256).hexdigest()

    def _node_tag(self, kind, name, label, value):
        return self.mac("node", kind, name, int(label), hashlib.sha256(value).hexdigest())

    def _grant_tag(self, serial, kind, holder, tool, target, expiry, parent, action_tag):
        return self.mac("grant", serial, kind, holder, tool, target, expiry, parent, action_tag)

    def _spent_tag(self, serial):
        return self.mac("spent", serial)

    def _plan_tag(self, serial, owner, reader, options):
        return self.mac("plan", serial, owner, reader, options)

    def _choice_tag(self, serial, idx):
        return self.mac("choice", serial, idx)

    def _key_check(self, init_hash):
        return self.mac("key-check", self.registry, self.agents_json, self.readers_json, init_hash)

    def _state_hash(self):
        nodes = [[r["kind"], r["name"], r["label"], hashlib.sha256(r["value"]).hexdigest(), r["tag"]]
                 for r in self.db.execute("SELECT kind,name,label,value,tag FROM nodes ORDER BY kind,name")]
        grants = [[r["id"], r["kind"], r["holder"], r["tool"], r["target"],
                   r["expiry"], r["parent"], r["action_tag"], r["tag"]]
                  for r in self.db.execute(
                      "SELECT id,kind,holder,tool,target,expiry,parent,action_tag,tag FROM grants ORDER BY id")]
        spent = [[r["id"], r["tag"]] for r in self.db.execute("SELECT id,tag FROM spent ORDER BY id")]
        plans = [list(r) for r in self.db.execute(
            "SELECT id,owner,reader,options,tag FROM plans ORDER BY id")]
        choices = [list(r) for r in self.db.execute("SELECT id,idx,tag FROM choices ORDER BY id")]
        return hashlib.sha256(encoded([nodes, grants, spent, plans, choices])).hexdigest()

    def _verify_live_state(self):
        """Reload and authenticate SQLite schema, meta, row MACs in nodes/grants/spent, and audit-head parity."""
        self.db.execute("PRAGMA writable_schema=RESET")
        if (not hmac.compare_digest(_schema_digest(self.db), EXPECTED_SCHEMA_HASH)
                or self.db.execute("SELECT COUNT(*) FROM sqlite_temp_master").fetchone()[0] != 0):
            return False
        meta = self.db.execute("SELECT * FROM meta WHERE id=1").fetchone()
        if (meta is None or meta["instance"] != self.instance
                or meta["registry"] != self.registry or meta["agents"] != self.agents_json
                or meta["readers"] != self.readers_json
                or type(meta["clock"]) is not int or meta["clock"] < 0
                or type(meta["init_hash"]) is not str or type(meta["key_check"]) is not str
                or not hmac.compare_digest(meta["key_check"], self._key_check(meta["init_hash"]))):
            return False
        seen_agents = set()
        for r in self.db.execute("SELECT kind,name,label,value,tag FROM nodes"):
            if (type(r["label"]) is not int or type(r["value"]) is not bytes or type(r["tag"]) is not str
                    or not hmac.compare_digest(
                        r["tag"], self._node_tag(r["kind"], r["name"], r["label"], r["value"]))):
                return False
            if r["kind"] == "agent":
                seen_agents.add(r["name"])
        if seen_agents != self.agents:
            return False
        gate_ids = set()
        for r in self.db.execute(
                "SELECT id,kind,holder,tool,target,expiry,parent,action_tag,tag FROM grants"):
            expected = self._grant_tag(r["id"], r["kind"], r["holder"], r["tool"], r["target"],
                                       r["expiry"], r["parent"], r["action_tag"])
            if type(r["tag"]) is not str or not hmac.compare_digest(r["tag"], expected):
                return False
            if r["kind"] == "gate":
                gate_ids.add(r["id"])
        for r in self.db.execute("SELECT id,tag FROM spent"):
            if (r["id"] not in gate_ids or type(r["tag"]) is not str
                    or not hmac.compare_digest(r["tag"], self._spent_tag(r["id"]))):
                return False
        plan_ids = set()
        for r in self.db.execute("SELECT id,owner,reader,options,tag FROM plans"):
            if (type(r["tag"]) is not str or not hmac.compare_digest(
                    r["tag"], self._plan_tag(r["id"], r["owner"], r["reader"], r["options"]))):
                return False
            plan_ids.add(r["id"])
        for r in self.db.execute("SELECT id,idx,tag FROM choices"):
            if (r["id"] not in plan_ids or type(r["idx"]) is not int or type(r["tag"]) is not str
                    or not hmac.compare_digest(r["tag"], self._choice_tag(r["id"], r["idx"]))):
                return False
        last = self.db.execute(
            "SELECT seq,event,actor,ref,clock,state_hash,tag FROM audit ORDER BY seq DESC LIMIT 1"
        ).fetchone()
        live_hash = self._state_hash()
        if last is None:
            return meta["clock"] == 0 and hmac.compare_digest(live_hash, meta["init_hash"])
        if (type(last["seq"]) is not int or last["seq"] < 1
                or type(last["clock"]) is not int or type(last["state_hash"]) is not str
                or type(last["tag"]) is not str or meta["clock"] != last["clock"]
                or not hmac.compare_digest(live_hash, last["state_hash"])):
            return False
        if last["seq"] == 1:
            prev_tag = ""
        else:
            prev = self.db.execute("SELECT tag FROM audit WHERE seq=?", (last["seq"] - 1,)).fetchone()
            if prev is None or type(prev["tag"]) is not str:
                return False
            prev_tag = prev["tag"]
        expected_head = self.mac("audit", last["seq"], prev_tag, last["event"], last["actor"],
                                 last["ref"], last["clock"], last["state_hash"])
        return hmac.compare_digest(last["tag"], expected_head)

    @contextmanager
    def tx(self):
        with self.lock:
            if self.closed or self.busy or self.poisoned:
                raise RuntimeError("broker unavailable")
            self.db.execute("BEGIN IMMEDIATE")
            try:
                if not self._verify_live_state():
                    self.poisoned = True
                    raise ValueError("broker integrity check failed")
                yield
                self.db.commit()
            except BaseException:
                self.db.rollback()
                raise

    def now(self):
        # A backwards wall clock cannot resurrect an observed expiry.
        stamp = max(0, int(self.clock()), self.db.execute("SELECT clock FROM meta").fetchone()[0])
        self.db.execute("UPDATE meta SET clock=?", (stamp,))
        return stamp

    def audit(self, event, actor, ref=""):
        prev = self.db.execute("SELECT seq,tag FROM audit ORDER BY seq DESC LIMIT 1").fetchone()
        seq, link = (prev[0] + 1, prev[1]) if prev else (1, "")
        clock = self.db.execute("SELECT clock FROM meta WHERE id=1").fetchone()[0]
        state_hash = self._state_hash()
        tag = self.mac("audit", seq, link, event, actor, ref, clock, state_hash)
        self.db.execute("INSERT INTO audit VALUES (?,?,?,?,?,?,?)",
                        (seq, event, actor, ref, clock, state_hash, tag))

    def audit_head(self):
        """Return (seq, tag) of the latest audit entry for external anchoring."""
        with self.lock:
            row = self.db.execute("SELECT seq,tag FROM audit ORDER BY seq DESC LIMIT 1").fetchone()
            return (row["seq"], row["tag"]) if row else (0, "")

    def verify_audit(self):
        """Verify metadata, every row MAC in nodes/grants/spent, the full audit chain, and live parity."""
        with self.lock:
            if not self._verify_live_state():
                return False
            link = ""
            prev_clock = 0
            for seq, row in enumerate(self.db.execute("SELECT * FROM audit ORDER BY seq"), 1):
                if (row["seq"] != seq or type(row["clock"]) is not int or row["clock"] < prev_clock
                        or type(row["tag"]) is not str
                        or not hmac.compare_digest(
                            row["tag"], self.mac("audit", seq, link, row["event"], row["actor"],
                                                 row["ref"], row["clock"], row["state_hash"]))):
                    return False
                link = row["tag"]
                prev_clock = row["clock"]
            return True

    def _recover_open_reservations(self):
        """Fail closed on reopen if a prior crash left a reserve without returned/aborted."""
        pending = {}
        for row in self.db.execute("SELECT event,actor,ref FROM audit ORDER BY seq"):
            if row["event"] == "reserve":
                pending[row["ref"]] = row["actor"]
            elif row["event"] in ("returned", "aborted", "recovered-crash"):
                pending.pop(row["ref"], None)
        if pending:
            with self.tx():
                for ref, actor in pending.items():
                    self.mark("agent", actor, Label.UNKNOWN, b"")
                    self.audit("recovered-crash", actor, ref)

    def check_actor(self, p):
        if type(p) is not str or p not in self.agents:
            raise ValueError("unbound principal")

    def node(self, kind, name):
        return self.db.execute("SELECT label,value FROM nodes WHERE kind=? AND name=?", (kind, name)).fetchone()

    def mark(self, kind, name, label, value):
        row = self.node(kind, name)
        merged = (row["label"] if row is not None else 0) | int(label)
        tag = self._node_tag(kind, name, merged, value)
        self.db.execute("""INSERT INTO nodes VALUES (?,?,?,?,?) ON CONFLICT(kind,name) DO UPDATE SET
                        label=excluded.label,value=excluded.value,tag=excluded.tag""",
                        (kind, name, merged, value, tag))

    def observe(self, p, origin, value):
        """Called by the authenticated source connector before bytes are made available."""
        self.check_actor(p)
        known = type(origin) is str and origin in ORIGINS
        if known and (type(value) is not bytes or len(value) > MAX):
            with self.tx():
                self.mark("agent", p, ORIGINS[origin], b"")
                self.audit("observe-rejected", p, origin)
            raise ValueError("observed payload must be bytes within MAX")
        label = ORIGINS[origin] if known else Label.UNKNOWN
        if type(value) is not bytes or len(value) > MAX:
            value, label = b"", Label.UNKNOWN
        with self.tx():
            self.mark("agent", p, label, value)
            self.audit("observe", p, origin if known else "unknown")

    @staticmethod
    def check_store(kind, name):
        if type(kind) is not str or kind not in STORES or type(name) is not str or not re.fullmatch(
                r"[a-z][a-z0-9_-]{0,63}", name):
            raise ValueError("invalid internal record")

    def save(self, p, kind, name, value=None):
        """Broker-private virtual file. A generated summary inherits the entire writer context."""
        self.check_actor(p)
        self.check_store(kind, name)
        with self.tx():
            label, current = self.node("agent", p)
            if value is None:
                value = current
            if type(value) is not bytes or len(value) > MAX:
                raise ValueError("invalid internal value")
            self.mark(kind, name, label, value)
            self.audit("save", p, encoded([kind, name]).decode("ascii"))

    def restore(self, p, kind, name):
        self.check_actor(p)
        self.check_store(kind, name)
        with self.tx():
            row = self.node(kind, name)
            label, value = (row["label"], row["value"]) if row is not None else (Label.UNKNOWN, b"")
            self.mark("agent", p, label, value)
            self.audit("restore", p, encoded([kind, name]).decode("ascii"))

    def relay(self, src, dst):
        self.check_actor(src)
        self.check_actor(dst)
        with self.tx():
            row = self.node("agent", src)
            self.mark("agent", dst, row["label"], row["value"])
            self.audit("relay", src, dst)

    def issue(self, kind, holder, tool, target, expiry, parent="", tag="", issuer="operator"):
        serial = secrets.token_hex(16)
        row_tag = self._grant_tag(serial, kind, holder, tool, target, expiry, parent, tag)
        self.db.execute("INSERT INTO grants VALUES (?,?,?,?,?,?,?,?,?)",
                        (serial, kind, holder, tool, target, expiry, parent, tag, row_tag))
        receipt = encoded([serial, holder, tool, target, expiry, parent, tag]).decode("ascii")
        self.audit("issue-" + kind, issuer, receipt)
        return serial + "." + self.mac("handle", kind, serial)

    def decode(self, token, kind):
        if type(token) is not str or len(token) != 97 or not re.fullmatch(r"[0-9a-f]{32}\.[0-9a-f]{64}", token):
            return None
        serial, sig = token.split(".")
        if not hmac.compare_digest(sig, self.mac("handle", kind, serial)):
            return None
        row = self.db.execute("SELECT * FROM grants WHERE id=? AND kind=?", (serial, kind)).fetchone()
        if row is None:
            return None
        expected = self._grant_tag(row["id"], row["kind"], row["holder"], row["tool"], row["target"],
                                   row["expiry"], row["parent"], row["action_tag"])
        if not hmac.compare_digest(row["tag"], expected):
            return None
        return row

    @staticmethod
    def live(stamp, expiry):
        return type(expiry) is int and stamp < expiry < 2**63

    def grant(self, holder, tool, expiry, scope=None):
        """Authority-plane provisioning. Never put this function in the worker RPC table."""
        self.check_actor(holder)
        with self.tx():
            ep = CATALOG.get(tool)
            scope = ep.target if ep and scope is None else scope
            path = canonical(scope)
            if not ep or not path or path[0] != ep.root or not self.live(self.now(), expiry):
                raise ValueError("invalid grant")
            return self.issue("lease", holder, tool, scope, expiry)

    def delegate(self, p, token, dst, expiry, scope=None):
        """A clean, non-reader holder hands on the same endpoint with a narrower scope and life."""
        self.check_actor(p)
        self.check_actor(dst)
        with self.tx():
            lease = self.decode(token, "lease")
            stamp = self.now()
            scope = lease["target"] if lease and scope is None else scope
            if (not lease or lease["holder"] != p or not self.live(stamp, expiry)
                    or p in self.readers or dst in self.readers
                    or not in_scope(lease["tool"], canonical(lease["target"]), canonical(scope))
                    or expiry > lease["expiry"] or not can_delegate(self.node("agent", p)["label"])):
                self.audit("deny-delegation", p)
                return None
            return self.issue("lease", dst, lease["tool"], scope, expiry, lease["id"], issuer=p)

    def action_tag(self, action):
        return self.mac("action", action.tool, action.target, self.bindings[action.tool], action.body.hex())

    def operator_approve(self, p, lease_token, action, expiry):
        """Call only from a separate authenticated human UI after showing the exact action."""
        self.check_actor(p)
        with self.tx():
            lease = self.decode(lease_token, "lease")
            if (not can_endorse(self.node("agent", p)["label"]) or p in self.readers
                    or not lease or lease["holder"] != p or type(action) is not Action or not action.valid()
                    or action.tool not in self.bindings or not role_ok(False, action.tool)
                    or lease["tool"] != action.tool
                    or not in_scope(action.tool, canonical(lease["target"]), canonical(action.target))
                    or not self.live(self.now(), expiry) or expiry > lease["expiry"]):
                raise ValueError("invalid endorsement")
            return self.issue("gate", p, action.tool, action.target, expiry, lease["id"], self.action_tag(action))

    def commit_plan(self, p, reader, options):
        """Host-mediated. A clean planner fixes the only answers its quarantined reader can give.
        A reader has at most one pending plan, so an answer can belong to one plan only."""
        self.check_actor(p)
        self.check_actor(reader)
        with self.tx():
            pending = self.db.execute(
                "SELECT 1 FROM plans WHERE reader=? AND id NOT IN (SELECT id FROM choices)",
                (reader,)).fetchone()
            if (p in self.readers or reader not in self.readers or pending
                    or self.node("agent", p)["label"] != Label.CLEAN
                    or type(options) not in (list, tuple) or not 0 < len(options) <= MAX_OPTIONS
                    or any(type(o) is not bytes or not 0 < len(o) <= MAX_OPTION for o in options)):
                self.audit("deny-commit", p)
                return None
            serial = secrets.token_hex(16)
            packed = encoded([o.hex() for o in options]).decode("ascii")
            self.db.execute("INSERT INTO plans VALUES (?,?,?,?,?)",
                            (serial, p, reader, packed, self._plan_tag(serial, p, reader, packed)))
            # The reader must answer after this commit (Lean `commit` clears the answer slot).
            self.mark("answer", reader, Label.CLEAN, b"")
            self.audit("commit", p, serial)
            return serial

    def extract(self, reader, plan):
        """Host-mediated. Release one index, once, if the reader's bytes equal a committed option."""
        self.check_actor(reader)
        with self.tx():
            row = self.db.execute("SELECT * FROM plans WHERE id=?", (plan,)).fetchone() \
                if type(plan) is str else None
            label = self.node("agent", reader)["label"]
            answer = self.node("answer", reader)
            value = answer["value"] if answer is not None else b""
            done = row and self.db.execute("SELECT 1 FROM choices WHERE id=?", (plan,)).fetchone()
            ok = (row and row["reader"] == reader and reader in self.readers and not done
                  and can_extract(label))
            wanted = value.hex()
            idx = next((i for i, o in enumerate(json.loads(row["options"])) if o == wanted),
                       None) if ok else None
            if idx is None:
                self.audit("deny-extract", reader)
                return None
            self.db.execute("INSERT INTO choices VALUES (?,?,?)",
                            (plan, idx, self._choice_tag(plan, idx)))
            self.mark("answer", reader, Label.CLEAN, b"")  # one answer, one plan
            self.audit("extract", reader, encoded([plan, idx]).decode("ascii"))
            return idx

    def view(self, p, kind="agent", name=None):
        """Mediated read channel. Label first, then bytes; never secret or unknown bytes."""
        self.check_actor(p)
        with self.tx():
            name = p if kind == "agent" and name is None else name
            row = None
            if kind == "agent" and name == p:
                row = self.node("agent", p)
            elif kind in STORES and type(name) is str and re.fullmatch(r"[a-z][a-z0-9_-]{0,63}", name):
                row = self.node(kind, name)
            else:
                self.audit("deny-view", p)
                return None
            label, value = (row["label"], row["value"]) if row is not None else (Label.UNKNOWN, b"")
            if not can_view(label):
                self.audit("deny-view", p)
                return None
            # Join the label only: the worker's own captured bytes stay as they were (Lean `view`).
            self.mark("agent", p, label, self.node("agent", p)["value"])
            self.audit("view", p, encoded([kind, name]).decode("ascii"))
            return value

    def deny(self, p):
        self.check_actor(p)
        with self.tx():
            self.audit("deny", p)
        return False

    def invoke(self, p, action, lease_token, gate_token=None, *, current=False):
        """Reserve/consume before calling a fixed backend; never return raw results or exceptions."""
        self.check_actor(p)
        with self.lock:
            with self.tx():
                stamp = self.now()
                row = self.node("agent", p)
                label, value = row["label"], row["value"]
                if current and type(action) is Action:
                    action = Action(action.tool, action.target, value)
                if type(action) is not Action or not action.valid() or action.tool not in self.handlers:
                    self.audit("deny", p)
                    return False
                path = canonical(action.target)
                lease = self.decode(lease_token, "lease")
                lease_ok = bool(lease and lease["holder"] == p and lease["tool"] == action.tool
                                and in_scope(action.tool, canonical(lease["target"]), path)
                                and stamp < lease["expiry"])
                gate = self.decode(gate_token, "gate") if gate_token is not None else None
                gate_ok = None if gate_token is None else bool(
                    gate and lease_ok and gate["holder"] == p and gate["parent"] == lease["id"]
                    and stamp < gate["expiry"] and gate["action_tag"] == self.action_tag(action)
                    and not self.db.execute("SELECT 1 FROM spent WHERE id=?", (gate["id"],)).fetchone())
                if (not role_ok(p in self.readers, action.tool)
                        or not permits(label, action.tool, lease_ok, gate_ok)):
                    self.audit("deny", p)
                    return False
                if gate:
                    self.db.execute("INSERT INTO spent VALUES (?,?)",
                                    (gate["id"], self._spent_tag(gate["id"])))
                ep = CATALOG[action.tool]
                # A quarantined model call keeps the reader's input bytes; others clear them.
                self.mark("agent", p, ep.result, value if action.tool == "quarantine.prompt" else b"")
                ref = encoded([lease["id"], gate["id"] if gate else "", action.tool, action.target,
                               self.action_tag(action), secrets.token_hex(8)]).decode("ascii")
                self.audit("reserve", p, ref)
            # Protect the entire interval from committed reservation through durable result capture.
            try:
                self.busy = True
                try:
                    try:
                        # The handler gets the canonical path below the endpoint root.
                        result = self.handlers[action.tool](action.body, path[1:])
                        success = type(result) is bytes and len(result) <= MAX
                    except Exception:
                        result, success = b"", False
                finally:
                    self.busy = False
                with self.tx():
                    # Only endpoints explicitly declared to return data may pass non-empty bytes.
                    if success and not ep.returns and result:
                        success = False
                    if success and action.tool == "quarantine.prompt":
                        # The answer goes only to the answer slot; the reader keeps its input
                        # bytes and takes the result label (Lean `Step.answer`).
                        self.mark("agent", p, ep.result, self.node("agent", p)["value"])
                        self.mark("answer", p, ep.result, result)
                    else:
                        self.mark("agent", p, ep.result if success else Label.UNKNOWN,
                                  result if success else b"")
                    self.audit("returned", p, ref)
            except BaseException:
                self.busy = False
                try:
                    with self.tx():
                        self.mark("agent", p, Label.UNKNOWN, b"")
                        self.audit("aborted", p, ref)
                except BaseException:
                    self.poisoned = True
                raise
            return True  # Authorization receipt. Backend error data stays private.
