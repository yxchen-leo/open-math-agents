import Lean.CoreM
import Lean.Util.FoldConsts

/-!
# Inspect one exact target at a time

For each declaration reachable through the elaborated types and values,
use Lean's import table to identify the module providing it. Count module
imports separately from modules which supply reachable declarations.
This diagnostic tool is separate from the theorem sources and replayers.
-/

open Lean

def inspectTarget (env : Environment) (root : Name) (must avoid : List Name) : IO Unit := do
  let some (.thmInfo _) := env.find? root | throw (IO.userError "missing theorem")
  let mods := env.header.moduleNames
  let sources := mods.filter (fun n => n.toString.startsWith "OAI.")
  let mut todo := [root]
  let mut used : Std.HashSet Name := {}
  let mut origins : Std.HashMap Name Nat := {}
  let mut count := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if used.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unchecked {n}")
    used := used.insert n
    let some i := env.getModuleIdxFor? n | throw (IO.userError s!"unknown origin {n}")
    let origin := mods[i]!
    if origin.toString.startsWith "OAI." then
      count := count + 1
      origins := origins.insert origin (origins.getD origin 0 + 1)
    for d in ci.getUsedConstantsAsSet do
      if !used.contains d then todo := d :: todo
    match ci with
    | .inductInfo info => todo := info.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unapproved axiom {n}")
    | _ => pure ()
  IO.println s!"root {root}"
  IO.println s!"reachable declarations {used.size}"
  IO.println s!"OAI imports {sources.size}"
  IO.println s!"OAI contributing modules {origins.size}"
  IO.println s!"OAI reachable declarations {count}"
  for n in must do
    if !used.contains n then throw (IO.userError s!"missing expected dependency {n}")
    IO.println s!"uses {n}"
  for n in avoid do
    if used.contains n then throw (IO.userError s!"unexpected dependency {n}")
    IO.println s!"excludes {n}"
  for n in sources do
    IO.println s!"source {n} {origins.getD n 0}"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw (IO.userError "expected one module")
  let abc := `OAI.NumberTheory.ABC.abc
  let constant := `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
  let reduction := `OAI.NumberTheory.ABC.Rational.reduction
  let forb := `OAI.NumberTheory.ABC.Rational.forbidden
  let assembly := `OAI.NumberTheory.ABC.Rational.assemble
  let obstruction := `OAI.NumberTheory.ABC.finite_obstruction
  let eff := `OAI.NumberTheory.ABC.Effective.log_radical_bound
  let target := `Erdos137.erdos_137.variants.multiple_powerful_factors
  let excluded := [`sorryAx,`ABC.abc,`OAI.NumberTheory.ABC.Effective.effective_abc]
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    if mod == "Compact433" || mod == "CompactNative" then
      let fc := mod == "Compact433"
      inspectTarget env (if fc then `OMA.solution else target)
        [abc,constant,reduction,forb,assembly,obstruction,`E137Proof.Elementary.Sextic.lower]
        ([eff] ++ excluded ++ (if fc then [target] else []))
    else if mod == "SquareTarget433" || mod == "SquareTarget137" then
      let imports := env.header.moduleNames
      for m in imports do
        if [`OAI.NumberTheory.ABC.Main,`OAI.NumberTheory.ABC.Rational.Reduction,
            `OAI.NumberTheory.ABC.Rational.Deduction].contains m ||
            m.toString.startsWith "OAI.NumberTheory.ABC.Effective." then
          throw (IO.userError s!"unexpected import {m}")
      inspectTarget env `E137Proof.Squares.solution
        [assembly,obstruction,`E137Proof.Squares.of_list,`E137Proof.Squares.square_list]
        ([abc,constant,reduction,forb,eff,target,`OAI.NumberTheory.ABC.Conjecture,
          `OAI.NumberTheory.ABC.Rational.of_forbidden,`E137Proof.FiniteABC] ++ excluded)
    else if mod == "OneScale433" || mod == "OneScale137" then
      let imports := env.header.moduleNames
      for m in imports do
        if [`OAI.NumberTheory.ABC.Main,`OAI.NumberTheory.ABC.Rational.Reduction,
            `OAI.NumberTheory.ABC.Rational.Deduction].contains m ||
            m.toString.startsWith "OAI.NumberTheory.ABC.Effective." then
          throw (IO.userError s!"unexpected import {m}")
      inspectTarget env `OMA.solution
        [assembly,obstruction,`E137Proof.OneScale.one_scale,`E137Proof.OneScale.one_power,
          `E137Proof.Explicit.sextic_at, `E137Proof.Elementary.low]
        ([abc,constant,reduction,forb,eff,target,`OAI.NumberTheory.ABC.Conjecture,
          `OAI.NumberTheory.ABC.Rational.of_forbidden,`E137Proof.FiniteABC,
          `E137Proof.Elementary.Sextic.lower, `H1Finish.polynomial] ++ excluded)
    else if mod == "Cubic433" || mod == "Cubic137" then
      for m in env.header.moduleNames do
        if [`OAI.NumberTheory.ABC.Main,`OAI.NumberTheory.ABC.Rational.Reduction,
            `OAI.NumberTheory.ABC.Rational.Deduction].contains m ||
            m.toString.startsWith "OAI.NumberTheory.ABC.Effective." then
          throw (IO.userError s!"unexpected import {m}")
      inspectTarget env `OMA.solution
        [assembly,obstruction,`E137Proof.Cubic.cubic_list,`E137Proof.Cubic.of_list,
         `E137Proof.Cubic.quotient_count,`E137Proof.Cubic.quotient_small,`E137Proof.Cubic.high,
         `E137Proof.Cubic.identity,`E137Proof.Cubic.product_four,`E137Proof.Quartic.primorial_six,
         `E137Proof.Cubic.many_of_input,`E137Proof.Cubic.low]
        ([abc,constant,reduction,forb,eff,target,`OAI.NumberTheory.ABC.Conjecture,
          `OAI.NumberTheory.ABC.Rational.of_forbidden,`E137Proof.FiniteABC,
          `E137Proof.Elementary.Sextic.lower,`H1Finish.polynomial,
          `E137Proof.Quartic.identity,`E137Proof.Squares.square_list] ++ excluded)
    else if mod == "Pair433" || mod == "Pair137" then
      for m in env.header.moduleNames do
        if [`OAI.NumberTheory.ABC.Main,`OAI.NumberTheory.ABC.Rational.Reduction,
            `OAI.NumberTheory.ABC.Rational.Deduction].contains m ||
            m.toString.startsWith "OAI.NumberTheory.ABC.Effective." then
          throw (IO.userError s!"unexpected import {m}")
      inspectTarget env `OMA.solution
        [assembly,obstruction,`E137Proof.Square64.square_list,`E137Proof.Square64.of_list,
         `E137Proof.Pairs.gap_drop,`E137Proof.Pairs.bounded,`E137Proof.Pairs.count,
         `E137Proof.Pairs.slack,`E137Proof.Pairs.three_product,`E137Proof.Pairs.high,
         `E137Proof.Cubic.quotient_count,`E137Proof.Quartic.primorial_six,
         `E137Proof.Pairs.many_of_input,`E137Proof.Pairs.low]
        ([abc,constant,reduction,forb,eff,target,`OAI.NumberTheory.ABC.Conjecture,
          `OAI.NumberTheory.ABC.Rational.of_forbidden,`E137Proof.FiniteABC,
          `E137Proof.Elementary.Sextic.lower,`H1Finish.polynomial,
          `E137Proof.Quartic.identity,`E137Proof.Squares.square_list,`E137Proof.Cubic.cubic_list] ++ excluded)
    else if mod == "ExplicitThreshold433" || mod == "ExplicitRam137" then
      inspectTarget env (if mod == "ExplicitThreshold433" then `OMA.solution
          else `E137Proof.Explicit.short_solution)
        [eff,`OAI.NumberTheory.ABC.Effective.one_target,
         `OAI.NumberTheory.ABC.Effective.Line.nonvanishing,`E137Proof.Explicit.sextic_at]
        ([abc,constant,reduction,forb,assembly,obstruction,target] ++ excluded)
    else throw (IO.userError "unsupported module")
    IO.println "dependency audit OK"
    return 0
