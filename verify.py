"""Rebuild proof, differential and mutation evidence; generate the standalone dashboard."""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import unittest
from contextlib import ExitStack
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

from kernel import Action, Broker, CATALOG, Label, canonical

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tests"))
from controls import (
    ignore_extract_secrecy,
    ignore_integrity,
    ignore_integrity_delegate,
    ignore_role,
    ignore_scope,
    ignore_secrecy,
    ignore_secrecy_endorse,
    ignore_view_secrecy,
)
from test_kernel import KernelTests

PROOFS = """noTaintedEscalation secretConfinement stepMonotone multiHopConfinement
writerConfinement causalPrivilegeConfinement causalSecretConfinement spentPersists
consumedCannotReplay taintedCannotDelegate delegatedAuthorityAttenuation
endorseSoundness endorseRefusesSecretOrUnknown effectRequiresAuthorization
authorizedPathConfined noTraversal attenuatedPathWithinRoot readerCannotDelegate
readerNoSideEffects quarantineReaderOnly endorseRefusesReader commitRequiresClean
extractBounded extractPreservesAuthority extractRefusesSecretOrUnknown extractOnce
dualLLMPlannerClean freshAnswerRequired commitAnswerRelease viewConfinement viewRefusesSecretOrUnknown
viewStep""".split()
INPUTS = ("Kernel.lean", "Conformance.lean", "lean-toolchain", "lakefile.toml", "kernel.py",
          "adapter.py", "tests/test_kernel.py", "tests/controls.py", "verify.py",
          "report.template.html")


def run_lean(*args, env=None):
    proc = subprocess.run(["lean", *args], cwd=ROOT, capture_output=True, text=True, env=env)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(proc.stdout + proc.stderr)
    return proc.stdout


def proofs(build):
    out = run_lean("-DwarningAsError=true", "-o", str(build / "Kernel.olean"), "Kernel.lean")
    declarations = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'Broker\.(\w+)' depends on axioms: \[([^\]]*)\]", line)
        if not m:
            raise RuntimeError(line)
        axioms = sorted(m[2].split(", ")) if m[2] else []
        if not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError("Unexpected axiom in " + m[1])
        declarations[m[1]] = axioms
    if set(declarations) != set(PROOFS):
        raise RuntimeError("Proof inventory changed")
    print(f"Lean checked {len(declarations)} core named theorems. Dependency allowlist passed.")
    return declarations


ACTORS = {"worker": "worker-a", "reader": "reader-a"}
LEASE_MODES = ("absent", "expired", "valid", "child", "sibling", "escape")
GATE_MODES = ("absent", "invalid", "spent", "wrong_action", "valid")


class Case:
    """One fresh real SQLite broker per model decision, with recording callbacks only."""

    def __init__(self, build):
        self.path = build / "case.db"
        self.calls, self.stamp, self.answer = [], [100], b""
        handlers = {t: (lambda body, path, t=t: self.calls.append((t, body, path)) or
                        (self.answer if t == "quarantine.prompt" else b"")) for t in CATALOG}
        bindings = {t: hashlib.sha256(t.encode()).hexdigest() for t in CATALOG}
        self.b = Broker(self.path, secrets.token_bytes(32), handlers, lambda: self.stamp[0],
                        bindings=bindings, readers=("reader-a",))

    def close(self):
        self.b.close()
        self.path.unlink()
        Path(str(self.path) + ".owner").unlink(missing_ok=True)

    def label(self, who, mask, value=b"hi"):
        """Set a value with a clean origin, then raise exactly the label bits in mask."""
        self.b.observe(who, "operator", value)
        for bit, origin in ((Label.TAINT, "web"), (Label.SECRET, "vault"), (Label.UNKNOWN, None)):
            if mask & bit:
                self.b.observe(who, origin, value)

    def mint(self, actor, lease, action, spent=False):
        """Mirror an arbitrary model gate row: issued directly, like the Lean state field."""
        with self.b.tx():
            self.b.now()
            token = self.b.issue("gate", actor, action.tool, action.target, 190, lease.split(".")[0],
                                 self.b.action_tag(action))
            if spent:
                gid = token.split(".")[0]
                self.b.db.execute("INSERT INTO spent VALUES (?,?)", (gid, self.b._spent_tag(gid)))
                self.b.audit("test-spend", actor, gid)
        return token


def replay_invoke(case, role, mask, name, target, lease_mode, gate_mode):
    b, actor = case.b, ACTORS[role]
    action = Action(name, target, b"a" if CATALOG[name].data else b"")
    other = (Action(name, target, b"b") if CATALOG[name].data
             else Action("git.push", "repo/review") if name == "deploy"
             else Action("deploy", "service/staging"))
    case.stamp[0] = 50 if lease_mode == "expired" else 100
    lease = b.grant(actor, name, 100 if lease_mode == "expired" else 200)
    case.stamp[0] = 100
    gate = {"absent": lambda: None, "invalid": lambda: "invalid-handle",
            "spent": lambda: case.mint(actor, lease, action, spent=True),
            "wrong_action": lambda: case.mint(actor, lease, other),
            "valid": lambda: case.mint(actor, lease, action)}[gate_mode]()
    case.label(actor, mask)
    ok = b.invoke(actor, action, "" if lease_mode == "absent" else lease, gate)
    expected = [(name, action.body, canonical(target)[1:])] if ok else []
    if case.calls != expected:
        raise RuntimeError("Callback mismatch")
    return "true" if ok else "false"


def replay_view(case, role, mask, chan):
    b, actor = case.b, ACTORS[role]
    b.observe(actor, "operator", b"hi")
    if chan == "own":
        case.label(actor, mask)
        out = b.view(actor)
    elif chan == "store":
        case.label("worker-b", mask)
        b.save("worker-b", "scratch", "rec", b"st")
        out = b.view(actor, "scratch", "rec")
    elif chan == "missing":
        out = b.view(actor, "scratch", "missing")
    elif chan == "answer":
        out = b.view(actor, "answer", "reader-a")
    else:
        case.label("worker-b", mask)
        out = b.view(actor, "agent", "worker-b")
    row = b.node("agent", actor)
    return ("none" if out is None else out.hex()) + f"|{int(row['label'])}|{row['value'].hex()}"


def replay_extract(case, mask, answer, who, prior):
    b = case.b
    plan = b.commit_plan("worker-a", "reader-a", [b"a", b"b"])
    lease = b.grant("reader-a", "quarantine.prompt", 200)
    ask = Action("quarantine.prompt", "model/reader", b"q")
    if prior == "used":
        case.answer = b"a"
        if not b.invoke("reader-a", ask, lease) or b.extract("reader-a", plan) != 0:
            raise RuntimeError("Setup extract failed")
    case.answer = b"b" if answer == "match" else b"c"
    if not b.invoke("reader-a", ask, lease):
        raise RuntimeError("Setup answer failed")
    case.label("reader-a", mask)
    # The answer call itself adds TAINT, so the replayed reader label is mask | TAINT.
    if b.node("agent", "reader-a")["label"] != mask | Label.TAINT:
        raise RuntimeError("Reader label setup differs")
    out = b.extract("reader-a" if who == "reader" else "worker-a", plan)
    return "none" if out is None else str(out)


def replay_commit(case, role, mask, opts, prior):
    actor = ACTORS[role]
    if prior == "pending" and case.b.commit_plan("worker-b", "reader-a", [b"a"]) is None:
        raise RuntimeError("Setup commit failed")
    case.label(actor, mask)
    options = {"ok": [b"a", b"b"], "empty": [], "many": [b"a"] * 17, "blank": [b"a", b""]}[opts]
    return "true" if case.b.commit_plan(actor, "reader-a", options) is not None else "false"


REPLAY = {"invoke": (replay_invoke, 6), "view": (replay_view, 3), "extract": (replay_extract, 4),
          "commit": (replay_commit, 4)}


def conformance(build):
    output = run_lean("--run", "Conformance.lean", env=dict(os.environ, LEAN_PATH=str(build)))
    cells, counts, positive = set(), {}, {}
    for row in output.splitlines():
        kind, *fields = row.split("|")
        replay, width = REPLAY[kind]
        key, decision = tuple(fields[:width]), "|".join(fields[width:])
        if (kind, key) in cells:
            raise RuntimeError("Duplicate model case")
        cells.add((kind, key))
        mask_at = 0 if kind == "extract" else 1
        args = [int(x) if i == mask_at else x for i, x in enumerate(key)]
        case = Case(build)
        try:
            got = replay(case, *args)
        finally:
            case.close()
        if got != decision:
            raise RuntimeError(f"Model mismatch: {row} (broker {got})")
        counts[kind] = counts.get(kind, 0) + 1
        positive[kind] = positive.get(kind, 0) + (decision not in ("false", "none")
                                                  and not decision.startswith("none|"))
    expected = {"invoke": 2 * 8 * len(CATALOG) * len(LEASE_MODES) * len(GATE_MODES),
                "view": 80, "extract": 64, "commit": 128}
    if counts != expected or any(not 0 < positive[k] < counts[k] for k in expected):
        raise RuntimeError("Registry, coverage or positive controls differ")
    total = sum(counts.values())
    print(f"{total} real SQLite broker states agree with Lean "
          f"({positive['invoke']} dispatches, {positive['view']} views, "
          f"{positive['extract']} released answers, {positive['commit']} plans).")
    return {"cells": total, "allow": positive["invoke"], "sections": counts, "positive": positive}


def cases():
    names = unittest.defaultTestLoader.getTestCaseNames(KernelTests)
    rows = {n: {"id": n.removeprefix("test_"), "title": getattr(KernelTests, n).__doc__} for n in names}
    runs = (
        ("kernel", ()),
        ("integrity", (("kernel.permits", ignore_integrity), ("kernel.can_delegate", ignore_integrity_delegate))),
        ("secrecy", (("kernel.permits", ignore_secrecy), ("kernel.can_endorse", ignore_secrecy_endorse))),
        ("scope", (("kernel.in_scope", ignore_scope),)),
        ("role", (("kernel.role_ok", ignore_role),)),
        ("quarantine", (("kernel.can_extract", ignore_extract_secrecy),)),
        ("view", (("kernel.can_view", ignore_view_secrecy),)),
    )
    for name, patches in runs:
        instances = [KernelTests(n) for n in names]
        suite = unittest.TestSuite(instances)
        result = unittest.TestResult()
        with ExitStack() as stack:
            for target, fn in patches:
                stack.enter_context(patch(target, fn))
            suite.run(result)
        if result.errors or result.skipped or result.testsRun != len(names):
            raise RuntimeError(str(result.errors or result.skipped or "missing cases"))
        failures = {case._testMethodName for case, _ in result.failures}
        if (not patches and failures) or (patches and not failures):
            raise RuntimeError(str(result.failures or "undetected test mutation"))
        for n, instance in zip(names, instances):
            rows[n][name] = n not in failures
            if name == "kernel":
                rows[n]["trace"] = instance.trace
        print(f"{name}: {len(names) - len(failures)}/{len(names)} cases satisfied their assertions.")
    return list(rows.values())


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def generate():
    with tempfile.TemporaryDirectory() as temp:
        build = Path(temp)
        thms = proofs(build)
        differential = conformance(build)
    return {"verified": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "lean": run_lean("--version").strip(), "python": sys.version.split()[0],
            "proofs": thms, "parity": differential, "cases": cases(),
            "sources": {p: digest(p) for p in INPUTS}}


def dashboard(data):
    template = (ROOT / "report.template.html").read_text()
    # Inline only locally generated evidence. Escape the script terminator and HTML-significant bytes.
    inline = json.dumps(data, ensure_ascii=True).replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")
    return template.replace("@@EVIDENCE@@", inline).replace("@@DATE@@", html.escape(data["verified"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh evidence.json and report.html")
    args = parser.parse_args()
    data = generate()
    if args.write:
        (ROOT / "evidence.json").write_text(json.dumps(data, indent=2) + "\n")
        (ROOT / "report.html").write_text(dashboard(data))
    else:
        stored = json.loads((ROOT / "evidence.json").read_text())
        # Patch releases may differ; verify the entire proof/decision/case evidence and current sources.
        for key in ("proofs", "parity", "cases", "sources"):
            if data[key] != stored[key]:
                raise RuntimeError("Stale evidence: " + key)
        if (ROOT / "report.html").read_text() != dashboard(stored):
            raise RuntimeError("Report differs from verified evidence")
        print("Saved evidence and dashboard match.")


if __name__ == "__main__":
    main()
