"""Trusted connection factory. The worker transport carries only request bytes and a Boolean receipt."""
import json

from kernel import Action, MAX


def strict_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate field")
    return obj


def bind_worker(broker, principal):
    """The launcher pins principal from authenticated IPC peer credentials, outside worker JSON."""
    broker.check_actor(principal)

    def dispatch(frame):
        if type(frame) is not bytes or len(frame) > 8 * MAX:
            return broker.deny(principal)
        try:
            req = json.loads(frame.decode("utf-8"), object_pairs_hook=strict_object)
            if type(req) is not dict or not {"tool", "target", "lease"} <= req.keys():
                raise ValueError
            if req.keys() - {"tool", "target", "lease", "body", "gate", "current"}:
                raise ValueError
            if any(type(req[k]) is not str for k in req.keys() - {"current"}):
                raise ValueError
            current = req.get("current", False)
            if type(current) is not bool or (current and "body" in req):
                raise ValueError
            action = Action(req["tool"], req["target"], req.get("body", "").encode("utf-8"))
        except (ValueError, UnicodeError, RecursionError):
            return broker.deny(principal)
        return broker.invoke(principal, action, req["lease"], req.get("gate"), current=current)

    return dispatch
