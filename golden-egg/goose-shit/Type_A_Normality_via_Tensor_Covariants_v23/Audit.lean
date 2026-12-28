import Proof
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies for every logical declaration in Proof. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`Proof).isPrefixOf mod do continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        let .str base "_unsafe_rec" := ci.name
          | throwError "Unexpected executable declaration {ci.name}"
        unless md.constants.any (fun c => c.name == base && !c.isUnsafe && !c.isPartial) do
          throwError "Unexpected executable declaration {ci.name}"
        continue
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      let axs ← collectAxioms ci.name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Unapproved dependency {ax} in {ci.name}"
        found := found.insert ax
      count := count + 1
      if let .thmInfo _ := ci then thms := thms + 1
  unless count > 0 && thms > 0 && allowed.all (fun ax => found.contains ax) do
    throwError "Unexpected declaration or dependency set"
  logInfo m!"PASS. Checked {count} logical declarations including {thms} theorem declarations."
  logInfo m!"Union of all axiom dependencies {found.toList}"
