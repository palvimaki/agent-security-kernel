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

from kernel import Action, Broker, CATALOG, Label

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tests"))
from controls import (
    ignore_integrity,
    ignore_integrity_delegate,
    ignore_secrecy,
    ignore_secrecy_endorse,
)
from test_kernel import KernelTests

PROOFS = """noTaintedEscalation secretConfinement stepMonotone multiHopConfinement
writerConfinement causalPrivilegeConfinement causalSecretConfinement spentPersists
consumedCannotReplay taintedCannotDelegate delegatedAuthorityAttenuation
endorseSoundness endorseRefusesSecretOrUnknown effectRequiresAuthorization""".split()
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


def conformance(build):
    output = run_lean("--run", "Conformance.lean", env=dict(os.environ, LEAN_PATH=str(build)))
    cells = set()
    allowed = 0
    for row in output.splitlines():
        bits, name, target, lease_mode, gate_mode, decision = row.split("|")
        cell = (int(bits), name, target, lease_mode, gate_mode)
        if cell in cells:
            raise RuntimeError("Duplicate model case")
        cells.add(cell)
        path = build / "case.db"
        calls = []
        stamp = [100]
        handlers = {t: (lambda b, t=t: calls.append((t, b)) or b"") for t in CATALOG}
        bindings = {t: hashlib.sha256(t.encode()).hexdigest() for t in CATALOG}
        broker = Broker(path, secrets.token_bytes(32), handlers, lambda: stamp[0], bindings=bindings)
        try:
            actor = "worker-a"
            action = Action(name, target, b"a" if CATALOG[name].data else b"")
            other_action = (
                Action(name, target, b"b")
                if CATALOG[name].data
                else Action("git.push", "repo/review", b"")
                if name == "deploy"
                else Action("deploy", "service/staging", b"")
            )
            if lease_mode == "expired":
                stamp[0] = 50
                lease = broker.grant(actor, name, 100)
            else:
                lease = broker.grant(actor, name, 200)
            gate = None
            if gate_mode == "invalid":
                gate = "invalid-handle"
            elif gate_mode == "valid":
                gate = broker.operator_approve(actor, lease, action, 190 if lease_mode != "expired" else 90)
            elif gate_mode == "wrong_action":
                if other_action.tool == name:
                    gate = broker.operator_approve(actor, lease, other_action, 190 if lease_mode != "expired" else 90)
                else:
                    other_lease = broker.grant(actor, other_action.tool, 200)
                    gate = broker.operator_approve(actor, other_lease, other_action, 190)
            elif gate_mode == "spent":
                gate = broker.operator_approve(actor, lease, action, 190 if lease_mode != "expired" else 90)
                gate_id = gate.split(".")[0]
                with broker.tx():
                    broker.db.execute("INSERT INTO spent VALUES (?,?)",
                                      (gate_id, broker._spent_tag(gate_id)))
                    broker.audit("test-spend", actor, gate_id)
            stamp[0] = 100
            if int(bits) & Label.TAINT:
                broker.observe(actor, "web", b"")
            if int(bits) & Label.SECRET:
                broker.observe(actor, "vault", b"")
            if int(bits) & Label.UNKNOWN:
                broker.observe(actor, None, b"")
            ok = broker.invoke(actor, action, "" if lease_mode == "absent" else lease, gate)
            if (ok != (decision == "true") or calls != ([(name, action.body)] if ok else [])
                    or decision not in ("true", "false")):
                raise RuntimeError("Model mismatch: " + row)
            allowed += ok
        finally:
            broker.close()
            path.unlink()
            owner = Path(str(path) + ".owner")
            if owner.exists():
                owner.unlink()
    expected = {(i, name, ep.target, lease, gate) for i in range(8) for name, ep in CATALOG.items()
                for lease in ("absent", "expired", "valid")
                for gate in ("absent", "invalid", "spent", "wrong_action", "valid")}
    if cells != expected or not 0 < allowed < len(cells):
        raise RuntimeError("Registry, coverage or positive controls differ")
    print(f"{len(cells)} complete broker decisions agree with Lean ({allowed} dispatches).")
    return {"cells": len(cells), "allow": allowed}


def cases():
    names = unittest.defaultTestLoader.getTestCaseNames(KernelTests)
    rows = {n: {"id": n.removeprefix("test_"), "title": getattr(KernelTests, n).__doc__} for n in names}
    runs = (
        ("kernel", ()),
        ("integrity", (("kernel.permits", ignore_integrity), ("kernel.can_delegate", ignore_integrity_delegate))),
        ("secrecy", (("kernel.permits", ignore_secrecy), ("kernel.can_endorse", ignore_secrecy_endorse))),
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
