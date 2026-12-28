import Proof
import Lean.Util.FoldConsts

/-!
# Witness paths for the argument of Theorem 5.2

This check follows expressions in definition bodies and proof terms.
It omits dependencies present solely in declaration signatures.
Each printed arrow is a direct occurrence of the next constant.
-/

open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`Proof).isPrefixOf mod do continue
    for ci in md.constants do
      project := project.insert ci.name
  let root := `IsoComm.V23.Main.normality
  let mut parent : NameMap Name := {}
  parent := parent.insert root root
  let mut frontier := #[root]
  while !frontier.isEmpty do
    let mut next : Array Name := #[]
    for x in frontier do
      let some ci := env.find? x | throwError "Unknown declaration {x}"
      if let some body := ci.value? (allowOpaque := true) then
        for y in body.getUsedConstants do
          if project.contains y && !parent.contains y then
            parent := parent.insert y x
            next := next.push y
    frontier := next
  let goals := #[
    `IsoComm.V23.BaseOpen.directFirst,
    `IsoComm.V23.Induction.layer,
    `IsoComm.V23.Layers.unique,
    `IsoComm.V23.TestPush.obstruction_zero,
    `IsoComm.V23.Forward.obstruction_zero,
    `IsoComm.V19.Hilb.Glued.dimension_fiber,
    `IsoComm.V23.FiberBound.above_partition,
    `IsoComm.V23.FiberBound.strict_bound,
    `IsoComm.V23.DirectProof.surjective,
    `IsoComm.V23.Last.top_of_surj,
    `IsoComm.invariant_descent,
    `IsoComm.Cov.coefficients_descend,
    `IsoComm.V23.RationalGL.normalization,
    `IsoComm.V23.Scalars.product,
    `IsoComm.V23.Scalars.faithfullyFlat]
  for goal in goals do
    let mut x := goal
    let mut path := [x]
    while x != root do
      let some y := parent.find? x | throwError "Missing path to {x}"
      x := y
      path := x :: path
    let steps := path.map fun n => (toString n).replace "IsoComm.V23." ""
    logInfo (String.intercalate " -> " steps)
  logInfo m!"PASS. Found {goals.size} paths from the normality proof through declaration bodies."

