import Proof
import Lean.Util.CollectAxioms

/-!
# Dependency check for the proof by extension along the diagonal filtration

Every required landmark must occur in the transitive graph of project
declarations. Other global comparisons and earlier normality theorems
are excluded by name.
-/

open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut decls : NameSet := {}
  let mut nMods : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`Proof).isPrefixOf mod do continue
    nMods := nMods + 1
    for imp in md.imports do
      let m := imp.module
      unless (`Proof).isPrefixOf m || (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m ||
          (`Lean).isPrefixOf m || (`Std).isPrefixOf m do
        throwError "Unexpected direct import {m} in {mod}"
    for ci in md.constants do
      if let .axiomInfo _ := ci then throwError "Custom axiom {ci.name}"
      decls := decls.insert ci.name
  unless nMods == 1378 do throwError "Unexpected number of project modules {nMods}"
  logInfo m!"PASS. Direct imports of all {nMods} modules stay within the project, Lean and mathlib."
  let required := #[`IsoComm.V23.BaseOpen.direct_extension,
            `IsoComm.V23.Induction.iso,
            `IsoComm.V23.Induction.layer,
            `IsoComm.V23.TestPush.obstruction_zero,
            `IsoComm.V23.Forward.obstruction_zero,
            `IsoComm.V23.FiberBound.push5_top,
            `IsoComm.V23.DirectProof.surjective,
            `IsoComm.V23.Last.top_of_surj,
            `IsoComm.V23.RationalGL.normalization,
            `IsoComm.normal_of_top,
            `IsoComm.V23.Scalars.normal_down,
            `IsoComm.V23.DirectProof.normal,
            `IsoComm.V23.DirectProof.closed,
            `IsoComm.V23.DirectProof.geometric,
            `IsoComm.V23.Scalars.faithfullyFlat,
            `IsoComm.V23.FiberBound.affine_top_of_iso,
            `IsoComm.V23.DirectProof.entries,
            `IsoComm.V23.FiberBound.strict_bound,
            `IsoComm.Cov.coefficients_descend,
            `IsoComm.Cov.normal_of_vanishing]
  let extension := #[`IsoComm.V23.Triples.codimension,
            `IsoComm.V23.Hartogs.affine,
            `IsoComm.V23.Hartogs.sl_extension,
            `IsoComm.V23.Hartogs.sl_height_one,
            `IsoComm.V23.Hartogs.lift_height]
  let excluded := #[`IsoComm.theorem11,
            `IsoComm.theorem11_equations,
            `IsoComm.V19.Hilb.Compare.iso,
            `IsoComm.V23.Sheaves.comparison,
            `IsoComm.V23.Sheaves.geometricComparison,
            `IsoComm.V23.Layers.comparison,
            `IsoComm.V23.FiberBound.normal_via_geometric,
            `IsoComm.V23.theorem52,
            `IsoComm.V23.Hartogs.theorem52]
  for target in #[`IsoComm.V23.Main.normality, `IsoComm.V23.Main.rings, `IsoComm.V23.Main.theorem52] do
    let mut todo := #[target]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      let some ci := env.find? x | throwError "Missing declaration {x}"
      count := count + 1
      for y in ci.getUsedConstantsAsSet.toList do
        if decls.contains y then todo := todo.push y
    logInfo m!"{target} uses {count} project declarations including itself."
    let landmarks := if target == `IsoComm.V23.Main.theorem52 then required ++ extension else required
    for x in landmarks do
      unless seen.contains x do throwError "Missing required dependency {x}"
      logInfo m!"Found {x}"
    for x in excluded do
      if seen.contains x then throwError "Unexpected dependency {x}"
      logInfo m!"Excluded {x}"
    let ax ← collectAxioms target
    for a in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unapproved dependency {a} in {target}"
    logInfo m!"PASS. Checked the proof route and axioms of {target}."

#print IsoComm.NormalStalks
#print IsoComm.V23.glRing
#print IsoComm.V23.slRing
#print IsoComm.Extension
#check IsoComm.V23.param_coordinates
#check IsoComm.V23.traceless_iff
#check IsoComm.V23.closure_support
#check IsoComm.V23.closure_reduced
#check IsoComm.V23.BaseOpen.direct_extension
#check IsoComm.V23.DirectProof.geometric
#check IsoComm.V23.FiberBound.push5_top
#check IsoComm.V23.DirectProof.surjective
#check IsoComm.V23.DirectProof.entries
#check IsoComm.V23.DirectProof.normal
#check IsoComm.V23.DirectProof.normalization
#check IsoComm.V23.Main.normality
#check IsoComm.V23.Main.rings
#check IsoComm.V23.Main.theorem52
#print axioms IsoComm.V23.Main.normality
#print axioms IsoComm.V23.Main.rings
#print axioms IsoComm.V23.Main.theorem52

