import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Replay all declarations from the Proof.* modules in the transitive import
closure of Proof in the normality project. The initial kernel environment contains only the
external dependencies. Each project module is replayed in dependency order.
-/

open Lean

def projectModule (n : Name) : Bool := (`Proof).isPrefixOf n

def replayProject (target : Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut files : Array (Name × ModuleData) := #[]
  let mut todo : List (Name × Option ModuleData) := [(target, none)]
  while !todo.isEmpty do
    let (m, finished) := todo.head!
    todo := todo.tail!
    if let some part := finished then
      files := files.push (m,part)
    else if !seen.contains m then
      seen := seen.insert m
      if !projectModule m then
        unless (`Mathlib).isPrefixOf m || (`Lean).isPrefixOf m || (`Init).isPrefixOf m || (`Std).isPrefixOf m do
          throw <| IO.userError s!"Unexpected direct dependency {m}"
        deps := deps.push {module := m}
      else
        let path ← findOLean m
        let (part, _) ← readModuleData path
        if part.isModule then
          throw <| IO.userError s!"Unexpected module-format file {m}"
        todo := (m, some part) :: todo
        for imp in part.imports.reverse do
          todo := (imp.module, none) :: todo
  unless files.size == 1378 do
    throw <| IO.userError s!"Expected 1378 project modules, found {files.size}"
  for required in [`Proof.Normality, `Proof.V24DirectNormal, `Proof.V24DirectHartogs, `Proof.V24HartogsSLMain] do
    unless files.any (·.1 == required) do
      throw <| IO.userError s!"Missing module {required}"
  let initial ← importModules deps {}
  if initial.header.moduleNames.any projectModule then
    throw <| IO.userError "Initial environment contains project declarations"
  let mut kernel := initial.toKernelEnv
  let mut count := 0
  let mut thms := 0
  let mut repeats := 0
  let mut generated := 0
  IO.println s!"Target {target}, project modules {files.size}, imported dependency modules {initial.header.moduleNames.size}"
  (← IO.getStdout).flush
  for (m, part) in files do
    let mut current : Std.HashMap Name ConstantInfo := {}
    for ci in part.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .str root "_unsafe_rec" := ci.name then
          if part.constants.any (fun other => other.name == root && !other.isUnsafe && !other.isPartial) then
            IO.println s!"Generated executable copy excluded {ci.name}"
            generated := generated + 1
            continue
        throw <| IO.userError s!"Unexpected unsafe or partial constant {ci.name} in {m}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name} in {m}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Admitted constant {ci.name} in {m}"
      if let some other := kernel.find? ci.name then
        if other != ci then
          throw <| IO.userError s!"Conflicting pre-existing constant {ci.name} in {m}"
        repeats := repeats + 1
      else
        current := current.insert ci.name ci
        if let .thmInfo _ := ci then thms := thms + 1
    kernel ← kernel.replay current
    for (n, ci) in current do
      let some other := kernel.find? n | throw <| IO.userError s!"Missing replayed declaration {n}"
      if other != ci then
        throw <| IO.userError s!"Changed declaration {n} in {m}"
    count := count + current.size
    IO.println s!"{m} {current.size} {count}"
    (← IO.getStdout).flush
  unless files.size > 0 && files.back?.map Prod.fst == some target do
    throw <| IO.userError "Unexpected final module"
  for name in [`IsoComm.V23.Main.normality, `IsoComm.V23.Main.rings, `IsoComm.V23.Main.theorem52] do
    unless (kernel.find? name).isSome do
      throw <| IO.userError s!"Expected declaration not found {name}"
    IO.println s!"Verified {name}"
  IO.println s!"PASS. {files.size} modules, {count} distinct declarations, {thms} theorems, {repeats} identical repeats, {generated} compiler-generated copies excluded."

def main : IO Unit := replayProject `Proof
