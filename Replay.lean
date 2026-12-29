import Lean
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "CheckThree").toName
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := root}] {} 0
  IO.println s!"base {base.header.moduleNames.size} full {full.header.moduleNames.size} data {full.header.moduleData.size} base end {base.header.moduleNames.back?} full end {full.header.moduleNames.back?}"
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut generated := 0
  for name in full.header.moduleNames, data in full.header.moduleData do
    if !base.header.moduleNames.contains name then
      modules := modules + 1
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          generated := generated + 1
        if let .axiomInfo info := ci then
          if !ci.isUnsafe then throw <| IO.userError s!"Safe axiom {name} {info.name}"
          IO.println s!"unsafe entry {name} {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Shadowed {ci.name}"
        additions := additions.insert ci.name ci
  IO.println s!"{modules} modules beyond Std, {additions.size} unique declarations, {generated} unsafe or partial entries"
  let safe := additions.filter (fun _ ci => !ci.isUnsafe && !ci.isPartial)
  IO.println s!"Replaying {safe.size} safe declarations in a fresh Init + Std environment"
  (← IO.getStdout).flush
  let checked ← Environment.replay safe base
  let mut total := 0
  for (n, ci) in additions do
    unless ci.isUnsafe || ci.isPartial do
      unless checked.contains n do throw <| IO.userError s!"Missing {n}"
      total := total + 1
  IO.println s!"Kernel replay completed for {total} declarations."
  if root == `CheckThree then
    unless modules == 103 do throw <| IO.userError "Unexpected module count"
    for n in [`Binary.sharpUnrestricted, `ThreeCycle.Cycle.levelBound, `ThreeCycle.Cycle.branching,
        `ThreeCycle.Cycle.relabel, `ThreeCycle.eitherLetter, `ThreeCycle.extremal_iff,
        `ThreeCycle.maximum, `ThreeCycle.threshold, `ThreeSpec.sharp] do
      unless checked.contains n do throw <| IO.userError s!"Missing theorem {n}"
      let some original := full.find? n | throw <| IO.userError "Missing original"
      let some replayed := checked.find? n | throw <| IO.userError "Missing replay"
      unless original.type == replayed.type do throw <| IO.userError s!"Type mismatch {n}"
      IO.println s!"Replayed {n} with unchanged type"
