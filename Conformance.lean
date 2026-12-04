import Kernel
open Broker

-- Emit decideCall across 8 labels x 9 tools x 3 lease states x 5 gate states = 1,080 decisions.
def main : IO Unit := do
  let actor := Principal.worker 1
  for mask in [0:8] do
    let lab : Label := ⟨mask.testBit 0, mask.testBit 1, mask.testBit 2⟩
    for (name, target, tool) in catalog do
      let a : Action := ⟨name, target, if dataTool tool then [97] else []⟩
      let otherAction : Action :=
        if dataTool tool then ⟨name, target, [98]⟩
        else if name == "deploy" then ⟨"git.push", "repo/review", []⟩
        else ⟨"deploy", "service/staging", []⟩
      let liveLease : Lease := ⟨1, actor, name, target, 200⟩
      let expiredLease : Lease := ⟨1, actor, name, target, 100⟩
      let validGate : Gate := ⟨2, .operator, actor, 1, a, 190⟩
      let wrongActionGate : Gate := ⟨3, .operator, actor, 1, otherAction, 190⟩
      let spentGate : Gate := ⟨4, .operator, actor, 1, a, 190⟩
      for (leaseTag, leaseVal) in [("absent", none), ("expired", some expiredLease), ("valid", some liveLease)] do
        for (gateTag, gateVal, spentList) in [
          ("absent", Presented.absent, []),
          ("invalid", Presented.invalid, []),
          ("spent", Presented.signed spentGate, [4]),
          ("wrong_action", Presented.signed wrongActionGate, []),
          ("valid", Presented.signed validGate, [])
        ] do
          let s : State := ⟨fun _ => lab, [liveLease], [validGate, wrongActionGate, spentGate], spentList⟩
          let ok := decideCall s actor a 100 leaseVal gateVal
          IO.println s!"{mask}|{name}|{target}|{leaseTag}|{gateTag}|{ok}"
