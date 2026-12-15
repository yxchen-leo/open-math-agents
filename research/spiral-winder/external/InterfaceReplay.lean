import Lean.CoreM
import Lean.Replay

/-!
A supplementary replay for Lean 4.34.1 modules. Uses the same kernel entry
point as LeanChecker.lean. It reads *all* constants of the target module
including private proofs, while importing dependencies at the usual module
boundary. It rejects axiom, partial, unsafe and sorry declarations here.
This program does not replace a platform checker.
-/
open Lean

unsafe def checkOne (target : Name) : IO Unit := do
  let path ← findOLean target
  let mut files := #[path]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let p := level.adjustFileName path
    unless ← p.pathExists do
      throw <| IO.userError s!"Missing module part {p}"
    files := files.push p
  let parts ← readModuleDataParts files
  let some (signature, _) := parts[0]? | throw <| IO.userError "No exported part"
  let some (full, _) := parts.back? | throw <| IO.userError "No full data"
  unless signature.isModule && full.constants.size > 0 &&
      full.constNames.size == full.constants.size do
    throw <| IO.userError s!"Unexpected module data for {target}"
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for c in full.constants do
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsupported definition {c.name}"
    match c with
    | .axiomInfo _ => throw <| IO.userError s!"New axiom {c.name}"
    | .thmInfo v =>
      if v.value.hasSorry then throw <| IO.userError s!"Incomplete proof {c.name}"
      proofs := proofs + 1
    | .opaqueInfo v =>
      if v.value.hasSorry then throw <| IO.userError s!"Incomplete opaque definition {c.name}"
    | _ => pure ()
    if c.type.hasSorry || c.value?.any (·.hasSorry) then
      throw <| IO.userError s!"Incomplete declaration {c.name}"
    entries := entries.insert c.name c
  unless entries.size == full.constNames.size && full.constNames.all (entries.contains ·) do
    throw <| IO.userError "Declaration list mismatch"
  let imports := signature.imports
  let (_, data) ← (importModulesCore imports .exported).run
  let ctx ← finalizeImport data imports {} 0 false false (isModule := true)
  let checked ← ctx.toKernelEnv.replay entries
  for n in full.constNames do
    if (checked.find? n).isNone then throw <| IO.userError s!"Missing after replay {n}"
  IO.println s!"OK {target} declarations {entries.size} theorems {proofs}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw <| IO.userError "Supply one module name"
  checkOne mod.toName
