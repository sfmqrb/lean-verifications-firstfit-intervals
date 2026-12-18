import Lean.Replay

/-!
Replay project declarations in a second Lean process. Start from imports
outside the project, then invoke the kernel on the compiled declarations.
No project module is allowed in the starting environment.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.toArray.map String.toName
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for name in names do
    let (md, _) ← readModuleData (← findOLean name)
    for i in md.imports do
      unless names.contains i.module || deps.any (fun k => k.module == i.module) do
        deps := deps.push i
    for c in md.constants do
      if c.isTheorem then
        if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unverified theorem {c.name}"
        theorems := theorems + 1
      if c.isUnsafe then continue
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected partial declaration {c.name}"
        IO.println s!"Skipped compiler-generated recursion stub {c.name}"
        continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"Local axiom {c.name}"
      if decls.contains c.name then throw <| IO.userError s!"Duplicate {c.name}"
      decls := decls.insert c.name c
  if decls.isEmpty then throw <| IO.userError "No declarations supplied"
  let base ← importModules deps {} (trustLevel := 0)
  for mod in names do
    if base.header.moduleNames.contains mod then
      throw <| IO.userError s!"Project dependency already loaded: {mod}"
  for (name, _) in decls.toList do
    if base.contains name then throw <| IO.userError s!"Already defined: {name}"
  let checked ← base.replay decls
  for (name, _) in decls.toList do
    unless checked.contains name do throw <| IO.userError s!"Missing: {name}"
  IO.println s!"Kernel replay passed for {decls.size} safe, nonpartial declarations including all {theorems} theorem declarations from {names.size} project modules."
