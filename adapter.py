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
        """An invoke frame returns a Boolean receipt; a view frame returns bytes or None."""
        if type(frame) is not bytes or len(frame) > 8 * MAX:
            return broker.deny(principal)
        try:
            req = json.loads(frame.decode("utf-8"), object_pairs_hook=strict_object)
            if type(req) is not dict:
                raise ValueError
            if req.get("op") == "view":
                if req.keys() - {"op", "kind", "name"} or any(type(v) is not str for v in req.values()):
                    raise ValueError
                view = (req.get("kind", "agent"), req.get("name"))
            else:
                view = None
                if not {"tool", "target", "lease"} <= req.keys():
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
        if view:
            return broker.view(principal, *view)
        return broker.invoke(principal, action, req["lease"], req.get("gate"), current=current)

    return dispatch
