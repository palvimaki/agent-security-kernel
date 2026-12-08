import Kernel
open Broker

-- Emits every model decision that verify.py replays against a fresh real SQLite broker:
--   invoke  2 roles x 8 labels x 10 endpoints x 6 lease/scope cases x 5 gate cases = 4,800
--   view    2 roles x 8 labels x 5 channels                                       =    80
--   extract 8 labels x 2 answers x 2 callers x 2 histories                         =    64
--   commit  2 roles x 8 labels x 4 option lists x 2 (no plan, one pending plan)    =   128

def defaultScope : String → List String
  | "workspace.read" => ["workspace", "input"] | "worktree.write" => ["worktree", "result"]
  | "shell.run" => ["job", "check"] | "git.push" => ["repo", "review"]
  | "deploy" => ["service", "staging"] | "message.send" => ["channel", "review"]
  | "secret.read" => ["vault", "service"] | "log.emit" => ["log", "job"]
  | "prompt.send" => ["model", "worker"] | "quarantine.prompt" => ["model", "reader"]
  | _ => []

def labelOf (mask : Nat) : Label := ⟨mask.testBit 0, mask.testBit 1, mask.testBit 2⟩
def bits (l : Label) : Nat := (if l.taint then 1 else 0) + (if l.secret then 2 else 0) +
  (if l.unknown then 4 else 0)
def path (xs : List String) : String := "/".intercalate xs
def hex (xs : List UInt8) : String :=
  String.join (xs.map fun b => (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat))

def reader : Principal := .worker 9
def readers (p : Principal) : Bool := p == reader
-- The store record holds "st"; every other slot holds "hi", so an overwrite would show.
def blank (lab : Channel → Label) : State :=
  ⟨lab, [], [], [], readers, fun c => if c = .scratch "rec" then [115, 116] else [104, 105], [], []⟩

def roles : List (String × Principal) := [("worker", .worker 1), ("reader", reader)]

def main : IO Unit := do
  for (role, actor) in roles do
    for mask in [0:8] do
      for e in catalog do
        let scope := defaultScope e.name
        let body : List UInt8 := if dataTool e.tool then [97] else []
        for (leaseTag, target, live) in [("absent", scope, true), ("expired", scope, false),
            ("valid", scope, true), ("child", scope ++ ["sub"], true),
            ("sibling", [e.root, "other"], true), ("escape", scope ++ [".."], true)] do
          let a : Action := ⟨e.name, target, body⟩
          let other : Action :=
            if dataTool e.tool then ⟨e.name, target, [98]⟩
            else if e.name == "deploy" then ⟨"git.push", ["repo", "review"], []⟩
            else ⟨"deploy", ["service", "staging"], []⟩
          let lease : Lease := ⟨1, actor, e.name, scope, if live then 200 else 100⟩
          let lv := if leaseTag == "absent" then none else some lease
          for (gateTag, gate, spent) in [("absent", Presented.absent, []),
              ("invalid", Presented.invalid, []),
              ("spent", Presented.signed ⟨4, .operator, actor, 1, a, 190⟩, [4]),
              ("wrong_action", Presented.signed ⟨3, .operator, actor, 1, other, 190⟩, []),
              ("valid", Presented.signed ⟨2, .operator, actor, 1, a, 190⟩, [])] do
            let s : State := {blank (fun _ => labelOf mask) with leases := [lease], spent := spent}
            let ok := decideCall s actor a 100 lv gate
            IO.println s!"invoke|{role}|{mask}|{e.name}|{path target}|{leaseTag}|{gateTag}|{ok}"
  for (role, actor) in roles do
    for mask in [0:8] do
      let lab := labelOf mask
      let unk : Label := ⟨false, false, true⟩
      let cases : List (String × Channel × (Channel → Label)) := [
          ("own", .agent actor, fun _ => lab),
          ("store", .scratch "rec",
            fun c => if c = Channel.scratch "rec" then lab else clean),
          ("missing", .scratch "missing",
            fun c => if c = Channel.scratch "missing" then unk else clean),
          ("other", .agent (.worker 2),
            fun c => if c = Channel.agent (.worker 2) then lab else clean),
          ("answer", .answer reader, fun c => if c = Channel.answer reader then lab else clean)]
      for (chan, ch, labels) in cases do
        let (s', out) := view (blank labels) actor ch
        let shown := match out with | some b => hex b | none => "none"
        IO.println s!"view|{role}|{mask}|{chan}|{shown}|{bits (s'.labels (.agent actor))}|{hex (s'.values (.agent actor))}"
  for mask in [0:8] do
    for (answer, value) in [("match", [98]), ("nomatch", [99])] do
      for (who, caller) in [("reader", reader), ("planner", Principal.worker 1)] do
        for (prior, choices) in [("fresh", []), ("used", [(7, 0)])] do
          let pl : Plan := ⟨7, .worker 1, reader, [[97], [98]]⟩
          -- The answer call that fills the slot adds TAINT to the reader.
          let lab := join (labelOf mask) ⟨true, false, false⟩
          let s : State := {blank (fun c => if c = .agent reader then lab else clean) with
            plans := [pl], choices := choices,
            values := fun c => if c = .answer reader then value else []}
          let shown := match extract s caller 7 with | some (_, i) => toString i | none => "none"
          IO.println s!"extract|{mask}|{answer}|{who}|{prior}|{shown}"
  for (role, actor) in roles do
    for mask in [0:8] do
      for (optTag, opts) in [("ok", [[97], [98]]), ("empty", []),
          ("many", List.replicate 17 [97]), ("blank", [[97], []])] do
        for (prior, plans) in [("none", []), ("pending", [⟨5, .worker 2, reader, [[97]]⟩])] do
          let s := {blank (fun c => if c = .agent actor then labelOf mask else clean) with
            plans := plans}
          let ok := (commit s actor ⟨7, actor, reader, opts⟩).isSome
          IO.println s!"commit|{role}|{mask}|{optTag}|{prior}|{ok}"
