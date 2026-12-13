import Lean.CoreM
import Lean.Util.FoldConsts

/-!
# Optional dependency checks, outside all mathematical proof files

Use the elaborated proof bodies to test which of the three arguments a
given theorem actually uses. The kernel replayers check the same proof
bodies separately. This check concerns dependency separation only.
-/

open Lean

def references (env : Environment) (root : Name) : IO NameSet := do
  let mut todo := [root]
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if visited.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    visited := visited.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !visited.contains dep then todo := dep :: todo
    match ci with
    | .inductInfo info => todo := info.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unapproved axiom {n}")
    | _ => pure ()
  return visited

def testRoute (env : Environment) (name : Name) (must avoid : List Name) : IO Unit := do
  let used ← references env name
  IO.println s!"root {name}"
  for n in must do
    if !used.contains n then throw (IO.userError s!"missing expected dependency {n}")
    IO.println s!"  uses {n}"
  for n in avoid do
    if used.contains n then throw (IO.userError s!"unexpected dependency {n}")
    IO.println s!"  excludes {n}"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw (IO.userError "module name required")
  if mod == "Five137" || mod == "Five433" then
    let name := if mod == "Five433" then `OMA.solution else `E137Proof.Quartic.solution
    Lean.withImportModules #[{module := mod.toName}] {} fun env => do
      testRoute env name
        [`OAI.NumberTheory.ABC.abc,`E137Proof.Quartic.identity,`E137Proof.Quartic.gcd_bound,
          `E137Proof.Quartic.lower,`E137Proof.Quartic.five_product,`E137Proof.Quartic.ratio_low,
          `E137Proof.Quartic.primorial_six,`E137Proof.Quartic.pi_eventual]
        [`sorryAx,`ABC.abc,`Erdos137.erdos_137.variants.multiple_powerful_factors,
          `E137Proof.Elementary.Sextic.identity,`E137Proof.Elementary.Sextic.lower,
          `E137Proof.Elementary.low,`E137Proof.Elementary.upper,
          `H1Finish.polynomial,`E137Proof.radical_window,`E137Proof.Fold.cluster_bound]
    IO.println "quartic route audit OK"
    return 0
  if mod != "Suite137" && mod != "AuditPlus433" then throw (IO.userError "wrong input")
  let fc := mod == "AuditPlus433"
  let target := `Erdos137.erdos_137.variants.multiple_powerful_factors
  let abc := `OAI.NumberTheory.ABC.abc
  let three := `E137Proof.radical_window
  let poly := `H1Finish.polynomial
  let low := `E137Proof.Elementary.low
  let seven := `E137Proof.Elementary.Sextic.lower
  let descend := `E137Proof.Fold.cluster_bound
  let original := (if fc then [target] else []) ++ [`ABC.abc, `sorryAx]
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    testRoute env (if fc then `OMA.solution else target) [abc,three,poly]
      ([seven,descend,low] ++ original)
    testRoute env (if fc then `E137Audit.second_solution else `E137Proof.Elementary.solution)
      [abc,seven,low] ([three,poly,descend] ++ original)
    testRoute env (if fc then `E137Audit.third_solution else `E137Proof.Fold.solution)
      [abc,descend,low] ([three,poly,seven] ++ original)
    testRoute env `E137Proof.Fold.prescribed [`E137Proof.Fold.pell]
      ([abc,descend,seven,poly,three,low] ++ original)
    testRoute env `E137Proof.Fold.proposed_step [abc,descend]
      ([three,poly,seven,low] ++ original)
    IO.println "route audit OK"
    return 0
