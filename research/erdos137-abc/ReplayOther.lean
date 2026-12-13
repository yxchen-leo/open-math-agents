import Lean.CoreM
import Lean4Lean.Replay
import Lean.Util.FoldConsts

/-!
# Second replay with the Lean4Lean kernel implementation

Build as an executable in the pinned Lean4Lean checkout. This tool is
separate from the Lean proofs. It loads the complete declarations and
reconstructs a dependency closure. The roots are supplied on the command line.

The verification stage calls Lean4Lean.Replay.replay on just the declarations
needed for checking those roots. Include support for unfolding string
literals as in Lean4Lean's replay.lean. No trust in other imported theorems.
-/

open Lean

def auditReach (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut reached : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if reached.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"unresolved constant {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unverified dependency {n}")
    reached := reached.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !reached.contains dep then
        todo := dep :: todo
    if ci.hasStrLit then
      todo := ``String.ofList :: ``Char.ofNat :: todo
    match ci with
    | .inductInfo info => todo := info.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unexpected axiom {n}")
      axioms := axioms.insert n
    | _ => pure ()
  IO.println s!"{reached.size} declarations in the proof closure"
  for a in axioms do IO.println s!"axiom {a}"
  return reached

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mod :: names := args | throw (IO.userError "module and theorem names required")
  if names.isEmpty then throw (IO.userError "theorem name required")
  let roots := names.map String.toName
  let start ← IO.monoMsNow
  Lean.withImportModules #[{module := mod.toName}] {} (trustLevel := 0) fun env => do
    let cs ← auditReach env roots
    (← IO.getStdout).flush
    let (cnt,out) ← Lean4Lean.Replay.replay { newConstants := cs, checkQuot := true }
      (Lean.Kernel.Environment.empty mod.toName (stage₁ := false))
    IO.println s!"Lean4Lean checked {cnt} declarations"
    for n in roots do
      let some (.thmInfo ci) := out.find? n | throw (IO.userError s!"not a theorem: {n}")
      let some (.thmInfo orig) := env.find? n | throw (IO.userError s!"missing theorem: {n}")
      unless ci.type == orig.type do throw (IO.userError s!"changed type: {n}")
      IO.println s!"replayed {n}"
    IO.println s!"Lean4Lean fresh closure replay OK, {((← IO.monoMsNow) - start)} ms"
    return 0
