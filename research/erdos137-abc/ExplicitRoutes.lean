import Lean.CoreM
import Lean.Util.FoldConsts

/-!
# Optional dependency checks, outside all mathematical proof files

Use the elaborated proof bodies to test the dependencies of the explicit
bounds and the purely arithmetic estimates. The kernel replayers check the same proof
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
  if mod != "ExplicitRam137" && mod != "ExplicitThreshold433" then
    throw (IO.userError "wrong input")
  let fc := mod == "ExplicitThreshold433"
  let eff := `OAI.NumberTheory.ABC.Effective.log_radical_bound
  let abc := `OAI.NumberTheory.ABC.abc
  let target := `Erdos137.erdos_137.variants.multiple_powerful_factors
  let base := [abc, `ABC.abc, `sorryAx, target, `E137Proof.Sharp.theta_uniform,
    `H1Finish.polynomial, `E137Proof.Fold.cluster_bound]
  let tables := `E137Proof.Periodic.theta_limits
  let full := `E137Proof.Periodic.full_limits
  let low := `E137Proof.Explicit.low_at
  let high := `E137Proof.Explicit.sextic_at
  let pair := `E137Proof.Explicit.two_small
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    testRoute env `E137Proof.Explicit.solution [eff,low,high] ([tables,full,pair] ++ base)
    testRoute env `E137Proof.Explicit.sharp_height
      [eff,pair,`E137Proof.Fold.pell] ([tables,full] ++ base)
    testRoute env `E137Proof.Explicit.powerful_endpoint
      [eff,`E137Proof.Explicit.one_in_three,high] ([tables,full,pair] ++ base)
    testRoute env `E137Proof.Periodic.ram_bound
      [tables,`E137Proof.Periodic.residues,`E137Proof.Periodic.quotient_error]
      ([eff,high,pair,full] ++ base)
    testRoute env (if fc then `OMA.solution else `E137Proof.Explicit.short_solution)
      [eff,high,tables,`E137Proof.Periodic.refined] ([pair,full] ++ base)
    testRoute env `E137Proof.Explicit.first_change
      [eff,high,tables,full,`E137Proof.Sharp.edge_boundary] ([pair] ++ base)
    IO.println "explicit route audit OK"
    return 0
