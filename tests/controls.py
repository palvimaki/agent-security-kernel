"""Test-only mutations of the decision predicates. Receivers in the suite only record calls."""
from kernel import Label, can_delegate, can_endorse, permits


def ignore_integrity(label, tool, lease_ok, gate_ok):
    return permits(label & ~Label.TAINT, tool, lease_ok, gate_ok)


def ignore_integrity_delegate(label):
    return can_delegate(label & ~Label.TAINT)


def ignore_secrecy(label, tool, lease_ok, gate_ok):
    return permits(label & ~Label.SECRET, tool, lease_ok, gate_ok)


def ignore_secrecy_endorse(label):
    return can_endorse(label & ~Label.SECRET)


def ignore_role(reader, tool):
    return True


def ignore_scope(tool, scope, target):
    return scope is not None and target is not None


def ignore_extract_secrecy(label):
    return True


def ignore_view_secrecy(label):
    return True
