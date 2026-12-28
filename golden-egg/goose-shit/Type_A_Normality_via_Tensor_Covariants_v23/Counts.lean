import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Check for identical declarations from the Proof.* modules in the transitive import
closure of Proof in the normality project. The initial kernel environment contains only the
external dependencies. The check uses the initial environment before project replay.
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
  let kernel := initial.toKernelEnv
  let mut found : NameSet := {}
  let mut count : Nat := 0
  for (m, part) in files do
    for ci in part.constants do
      if ci.isUnsafe || ci.isPartial || found.contains ci.name then continue
      found := found.insert ci.name
      if let some other := kernel.find? ci.name then
        if other != ci then throw <| IO.userError s!"Inconsistent declaration {ci.name}"
        count := count + 1
        IO.println s!"Identical declaration already in Lean or mathlib, {ci.name} in {m}."
  unless count == 4 do throw <| IO.userError s!"Unexpected number of matches {count}"
  IO.println s!"PASS. {count} distinct declarations already present before project replay."

def main : IO Unit := replayProject `Proof
