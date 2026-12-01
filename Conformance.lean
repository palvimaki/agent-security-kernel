import Kernel
open Broker

-- Emit actual decideCall results, including decoding an invalid gate, absent lease and action lookup.
def main : IO Unit := do
  let actor := Principal.worker 1
  for mask in [0:8] do
    let lab : Label := ⟨mask.testBit 0, mask.testBit 1, mask.testBit 2⟩
    let s : State := ⟨fun _ => lab, []⟩
    for (name, target, tool) in catalog do
      let a : Action := ⟨name, target, if dataTool tool then [97] else []⟩
      let l : Lease := ⟨1, actor, name, target, 200⟩
      let g : Gate := ⟨2, .founder, actor, 1, a, 190⟩
      for lease in [false, true] do
        for (tag, gate) in [("absent", Presented.absent), ("invalid", .invalid), ("valid", .signed g)] do
          let ok := decideCall s actor a 100 (if lease then some l else none) gate
          IO.println s!"{mask}|{name}|{target}|{lease}|{tag}|{ok}"
