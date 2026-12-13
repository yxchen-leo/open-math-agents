import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Standalone audit tool for a proof, separate from every proof module

Collect the constants required to check the requested declarations. Reject
unsafe, partial and unapproved axiom dependencies. Replay this closure with
Lean.Kernel.Environment.replay starting with mkEmptyEnvironment, and check
that every requested name has been created as a theorem. The replayer is
Lean's own, also used by LeanChecker. This is a kernel recheck, not an
independent implementation of the type theory.

Usage: lean --run Replay137.lean Solution137 E137Proof.solution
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
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    let cs ← auditReach env roots
    let out ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    for n in roots do
      let some (.thmInfo ci) := out.find? n | throw (IO.userError s!"not a theorem: {n}")
      let some (.thmInfo orig) := env.find? n | throw (IO.userError s!"missing theorem: {n}")
      unless ci.type == orig.type do throw (IO.userError s!"changed type: {n}")
      IO.println s!"replayed {n}"
    IO.println s!"fresh closure replay OK, {((← IO.monoMsNow) - start)} ms"
    return 0
