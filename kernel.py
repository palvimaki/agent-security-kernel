"""Single-job trusted broker. Expose only the identity-bound JSON adapter to a worker."""
from __future__ import annotations

import fcntl
import hashlib
import hmac
import json
import os
import re
import secrets
import sqlite3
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


# Exact endpoint lookup is the parser. Nothing resolves a supplied filesystem path or command.
@dataclass(frozen=True)
class Endpoint:
    target: str
    data: bool = False
    result: Label = Label.CLEAN


CATALOG = MappingProxyType({
    "workspace.read": Endpoint("workspace/input", result=Label.TAINT),
    "worktree.write": Endpoint("worktree/result", data=True),
    "shell.run": Endpoint("job/check", result=Label.TAINT),
    "git.push": Endpoint("repo/review"),
    "deploy": Endpoint("service/staging"),
    "message.send": Endpoint("channel/review", data=True),
    "secret.read": Endpoint("vault/service", result=Label.SECRET),
    "log.emit": Endpoint("log/job", data=True),
    "prompt.send": Endpoint("model/worker", data=True),
})
ORIGINS = MappingProxyType(dict.fromkeys(("email", "web", "pr", "file", "tool"), Label.TAINT)
                           | {"founder": Label.CLEAN, "orchestrator": Label.CLEAN, "vault": Label.SECRET})
AGENTS = frozenset(("founder", "orchestrator", "worker-a", "worker-b", "worker-c"))
STORES = frozenset(("scratch", "memory", "summary", "message"))
MAX = 65536


def permits(label, tool, lease_ok, gate_ok):
    """gate_ok is None (absent), False (invalid) or True (valid). Mirrors Broker.policy."""
    return bool(lease_ok and not label & (Label.UNKNOWN | Label.SECRET)
                and gate_ok is not False
                and (not label & Label.TAINT or tool == "workspace.read" or gate_ok is True))


@dataclass(frozen=True)
class Action:
    tool: str
    target: str
    body: bytes = b""

    def valid(self):
        if type(self.tool) is not str or type(self.target) is not str or type(self.body) is not bytes:
            return False
        ep = CATALOG.get(self.tool)
        return bool(ep and self.target == ep.target and len(self.body) <= MAX and (ep.data or not self.body))


def encoded(parts):
    return json.dumps(parts, ensure_ascii=True, separators=(",", ":"), allow_nan=False).encode("ascii")


SCHEMA = """
CREATE TABLE meta (id INTEGER PRIMARY KEY CHECK(id=1), instance TEXT, key_check TEXT, registry TEXT, clock INTEGER);
CREATE TABLE nodes (kind TEXT, name TEXT, label INTEGER, value BLOB, PRIMARY KEY(kind,name));
CREATE TABLE grants (id TEXT PRIMARY KEY, kind TEXT, holder TEXT, tool TEXT, target TEXT,
                     expiry INTEGER, parent TEXT, action_tag TEXT);
CREATE TABLE spent (id TEXT PRIMARY KEY);
CREATE TABLE audit (seq INTEGER PRIMARY KEY, event TEXT, actor TEXT, ref TEXT, tag TEXT);
CREATE TRIGGER audit_no_update BEFORE UPDATE ON audit BEGIN SELECT RAISE(ABORT,'append only'); END;
CREATE TRIGGER audit_no_delete BEFORE DELETE ON audit BEGIN SELECT RAISE(ABORT,'append only'); END;
"""


class Broker:
    """Trusted host object, one live instance per database. Adapters run in the broker process.

    Host owns the directory, signing key, clock, callbacks and transport identity.
    Workers must be separate processes without access to any of those objects or files.
    """
    def __init__(self, path: Path, key: bytes, handlers: dict, clock=time.time, *, bindings):
        if type(key) is not bytes or len(key) < 32:
            raise ValueError("a separate private key of at least 32 bytes is required")
        if any(t not in CATALOG or not callable(fn) for t, fn in handlers.items()):
            raise ValueError("invalid endpoint registration")
        # Each reviewed adapter manifest identifies pinned inputs, destination and callback semantics.
        if set(bindings) != set(handlers) or any(type(v) is not str or
                not re.fullmatch(r"[0-9a-f]{64}", v) for v in bindings.values()):
            raise ValueError("every enabled endpoint needs an immutable manifest digest")
        self.bindings = MappingProxyType(dict(bindings))
        registry = hashlib.sha256(encoded(sorted(self.bindings.items()))).hexdigest()
        self.key, self.clock = key, clock
        self.handlers = MappingProxyType(dict(handlers))
        self.lock = threading.RLock()
        self.busy = False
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
                if empty:
                    self.db.executescript("BEGIN IMMEDIATE;" + SCHEMA)
                    self.instance = secrets.token_hex(16)
                    self.db.execute("INSERT INTO meta VALUES (1,?,?,?,0)",
                                    (self.instance, self.mac("key-check", registry), registry))
                    self.db.executemany("INSERT INTO nodes VALUES ('agent',?,0,X'')",
                                        [(p,) for p in sorted(AGENTS)])
                    self.db.commit()
                meta = self.db.execute("SELECT * FROM meta WHERE id=1").fetchone()
                self.instance = meta["instance"]
                if (registry != meta["registry"] or not hmac.compare_digest(
                        meta["key_check"], self.mac("key-check", registry)) or not self.verify_audit()):
                    raise ValueError("broker integrity check failed")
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

    @contextmanager
    def tx(self):
        with self.lock:
            if self.closed or self.busy:
                raise RuntimeError("broker unavailable")
            self.db.execute("BEGIN IMMEDIATE")
            try:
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
        self.db.execute("INSERT INTO audit VALUES (?,?,?,?,?)",
                        (seq, event, actor, ref, self.mac("audit", seq, link, event, actor, ref)))

    def verify_audit(self):
        with self.lock:
            link = ""
            for seq, row in enumerate(self.db.execute("SELECT * FROM audit ORDER BY seq"), 1):
                if row["seq"] != seq or not hmac.compare_digest(
                    row["tag"], self.mac("audit", seq, link, row["event"], row["actor"], row["ref"])
                ):
                    return False
                link = row["tag"]
            return True

    @staticmethod
    def check_actor(p):
        if type(p) is not str or p not in AGENTS:
            raise ValueError("unbound principal")

    def node(self, kind, name):
        return self.db.execute("SELECT label,value FROM nodes WHERE kind=? AND name=?", (kind, name)).fetchone()

    def mark(self, kind, name, label, value):
        self.db.execute("""INSERT INTO nodes VALUES (?,?,?,?) ON CONFLICT(kind,name) DO UPDATE SET
                        label=nodes.label | excluded.label,value=excluded.value""", (kind, name, int(label), value))

    def observe(self, p, origin, value):
        """Called by the authenticated source connector before bytes are made available."""
        self.check_actor(p)
        label = ORIGINS.get(origin, Label.UNKNOWN) if type(origin) is str else Label.UNKNOWN
        if type(value) is not bytes or len(value) > MAX:
            value, label = b"", Label.UNKNOWN
        with self.tx():
            self.mark("agent", p, label, value)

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

    def restore(self, p, kind, name):
        self.check_actor(p)
        self.check_store(kind, name)
        with self.tx():
            row = self.node(kind, name)
            label, value = row if row is not None else (Label.UNKNOWN, b"")
            self.mark("agent", p, label, value)

    def relay(self, src, dst):
        self.check_actor(src)
        self.check_actor(dst)
        with self.tx():
            self.mark("agent", dst, *self.node("agent", src))

    def issue(self, kind, holder, tool, target, expiry, parent="", tag="", issuer="founder"):
        serial = secrets.token_hex(16)
        self.db.execute("INSERT INTO grants VALUES (?,?,?,?,?,?,?,?)",
                        (serial, kind, holder, tool, target, expiry, parent, tag))
        receipt = encoded([serial, holder, tool, target, expiry, parent, tag]).decode("ascii")
        self.audit("issue-" + kind, issuer, receipt)
        return serial + "." + self.mac("handle", kind, serial)

    def decode(self, token, kind):
        if type(token) is not str or len(token) != 97 or not re.fullmatch(r"[0-9a-f]{32}\.[0-9a-f]{64}", token):
            return None
        serial, sig = token.split(".")
        if not hmac.compare_digest(sig, self.mac("handle", kind, serial)):
            return None
        return self.db.execute("SELECT * FROM grants WHERE id=? AND kind=?", (serial, kind)).fetchone()

    @staticmethod
    def live(stamp, expiry):
        return type(expiry) is int and stamp < expiry < 2**63

    def grant(self, holder, tool, expiry):
        """Authority-plane provisioning. Never put this function in the worker RPC table."""
        self.check_actor(holder)
        with self.tx():
            ep = CATALOG.get(tool)
            if not ep or not self.live(self.now(), expiry):
                raise ValueError("invalid grant")
            return self.issue("lease", holder, tool, ep.target, expiry)

    def delegate(self, p, token, dst, expiry):
        self.check_actor(p)
        self.check_actor(dst)
        with self.tx():
            lease = self.decode(token, "lease")
            stamp = self.now()
            if (not lease or lease["holder"] != p or not self.live(stamp, expiry)
                    or expiry > lease["expiry"] or self.node("agent", p)[0] != Label.CLEAN):
                self.audit("deny-delegation", p)
                return None
            return self.issue("lease", dst, lease["tool"], lease["target"], expiry, lease["id"], issuer=p)

    def action_tag(self, action):
        return self.mac("action", action.tool, action.target, self.bindings[action.tool], action.body.hex())

    def founder_approve(self, p, lease_token, action, expiry):
        """Call only from a separate authenticated human UI after showing the exact action."""
        self.check_actor(p)
        with self.tx():
            lease = self.decode(lease_token, "lease")
            if (self.node("agent", p)[0] & (Label.SECRET | Label.UNKNOWN)
                    or not lease or lease["holder"] != p or type(action) is not Action or not action.valid()
                    or action.tool not in self.bindings
                    or (lease["tool"], lease["target"]) != (action.tool, action.target)
                    or not self.live(self.now(), expiry) or expiry > lease["expiry"]):
                raise ValueError("invalid endorsement")
            return self.issue("gate", p, action.tool, action.target, expiry, lease["id"], self.action_tag(action))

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
                label, value = self.node("agent", p)
                if current and type(action) is Action:
                    action = Action(action.tool, action.target, value)
                if type(action) is not Action or not action.valid() or action.tool not in self.handlers:
                    self.audit("deny", p)
                    return False
                lease = self.decode(lease_token, "lease")
                lease_ok = bool(lease and lease["holder"] == p and lease["tool"] == action.tool
                                and lease["target"] == action.target and stamp < lease["expiry"])
                gate = self.decode(gate_token, "gate") if gate_token is not None else None
                gate_ok = None if gate_token is None else bool(
                    gate and lease_ok and gate["holder"] == p and gate["parent"] == lease["id"]
                    and stamp < gate["expiry"] and gate["action_tag"] == self.action_tag(action)
                    and not self.db.execute("SELECT 1 FROM spent WHERE id=?", (gate["id"],)).fetchone())
                if not permits(label, action.tool, lease_ok, gate_ok):
                    self.audit("deny", p)
                    return False
                if gate:
                    self.db.execute("INSERT INTO spent VALUES (?)", (gate["id"],))
                ref = encoded([lease["id"], gate["id"] if gate else "", action.tool, action.target,
                               self.action_tag(action)]).decode("ascii")
                self.audit("reserve", p, ref)
                ep = CATALOG[action.tool]
                self.mark("agent", p, ep.result, b"")
            # Same live owner and lock through callback and result capture. No automatic retry.
            self.busy = True
            try:
                result = self.handlers[action.tool](action.body)
                success = type(result) is bytes and len(result) <= MAX
            except Exception:
                result, success = b"", False
            finally:
                self.busy = False
            with self.tx():
                # Only endpoints with an explicit result classification may return data.
                if success and ep.result == Label.CLEAN and result:
                    success = False
                self.mark("agent", p, ep.result if success else Label.UNKNOWN, result if success else b"")
                self.audit("returned", p, ref)
            return True  # Authorization receipt. Backend error data stays private.
