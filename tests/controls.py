"""Test-only mutations of the decision predicate. Receivers in the suite only record calls."""
from kernel import Label, permits


def ignore_integrity(label, tool, lease_ok, gate_ok):
    return permits(label & ~Label.TAINT, tool, lease_ok, gate_ok)


def ignore_secrecy(label, tool, lease_ok, gate_ok):
    return permits(label & ~Label.SECRET, tool, lease_ok, gate_ok)
