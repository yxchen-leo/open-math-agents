import Lean.CoreM

/- This standalone audit reads two .olean files as data. In particular it
   never imports the reference theorem or its incomplete proof into a solution. -/
open Lean

unsafe def loadDecls (p : System.FilePath) : IO (Array ConstantInfo) := do
  let mut files := #[p]
  if ← (OLeanLevel.private.adjustFileName p).pathExists then
    files := #[p, OLeanLevel.server.adjustFileName p, OLeanLevel.private.adjustFileName p]
  let parts ← readModuleDataParts files
  let some (m, _) := parts.back? | throw <| IO.userError s!"no module data in {p}"
  return m.constants

def lookupDecl (cs : Array ConstantInfo) (n : Name) : IO ConstantInfo := do
  let some c := cs.find? (fun e => e.name == n)
    | throw <| IO.userError s!"missing declaration {n}"
  return c

def compareExpr (label : String) (a b : Expr) : IO Unit := do
  unless !a.hasMVar && !a.hasFVar && !a.hasLooseBVars && Expr.equal a b do
    throw <| IO.userError s!"mismatch or open expression: {label}"

def compareDecl (r s : Array ConstantInfo) (n : Name) : IO Unit := do
  let a ← lookupDecl r n
  let b ← lookupDecl s n
  unless a.levelParams == b.levelParams do
    throw <| IO.userError s!"universe mismatch: {n}"
  compareExpr s!"type of {n}" a.type b.type
  match a, b with
  | .defnInfo x, .defnInfo y =>
    compareExpr s!"body of {n}" x.value y.value
  | .inductInfo x, .inductInfo y =>
    unless x.numParams == y.numParams && x.numIndices == y.numIndices &&
           x.all == y.all && x.ctors == y.ctors && x.isUnsafe == y.isUnsafe do
      throw <| IO.userError s!"inductive mismatch: {n}"
  | .ctorInfo x, .ctorInfo y =>
    unless x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
        x.numFields == y.numFields && x.isUnsafe == y.isUnsafe do
      throw <| IO.userError s!"constructor mismatch: {n}"
  | _, _ => throw <| IO.userError s!"unexpected declaration: {n}"
  IO.println s!"identical: {n}"

unsafe def main (args : List String) : IO Unit := do
  let [reference, solution, id] := args
    | throw <| IO.userError "usage: Compare.lean Reference.olean CurveTargets.olean 116925"
  let shape ← match id with
    | "116925" => pure "spiral"
    | "506172" => pure "winderCurve"
    | "488066" => pure "quadratrix"
    | _ => throw <| IO.userError "unknown problem"
  let ns := ("OMA.S_mo_" ++ id).toName
  let r ← loadDecls reference
  let s ← loadDecls solution
  for n in ["lineThrough", "circleThrough", shape, "IsDrawn", "Constructible"] do
    compareDecl r s (.str ns n)
  let .inductInfo c ← lookupDecl r (.str ns "Constructible")
    | throw <| IO.userError "bad inductive"
  for n in c.ctors do compareDecl r s n
  let .thmInfo original ← lookupDecl r (.str ns "main")
    | throw <| IO.userError "missing original problem"
  let .defnInfo target ← lookupDecl s (.str ns "Target")
    | throw <| IO.userError "missing target"
  unless original.levelParams == target.levelParams && target.type == mkSort .zero do
    throw <| IO.userError "bad target definition"
  -- When a proposition is stored as a definition, Lean may move the
  -- synthesized proof of Nat.AtLeastTwo 2 to Target._proof_1. Substitute
  -- that one exact closed proof term, without erasing any expression.
  let mut body := target.value
  if id == "488066" && !Expr.equal original.type body then
    let aux := Name.str (.str ns "Target") "_proof_1"
    let .thmInfo pf ← lookupDecl s aux | throw <| IO.userError "expected auxiliary proof"
    unless pf.levelParams.isEmpty && !pf.value.hasFVar && !pf.value.hasMVar &&
        !pf.value.hasLooseBVars do throw <| IO.userError "unexpected proof term"
    body := body.replace fun e => if e == mkConst aux then some pf.value else none
    IO.println s!"inlined closed proof: {aux} : {pf.type}"
  compareExpr s!"{ns}.main vs Target" original.type body
  IO.println s!"identical: type of {ns}.main = body of {ns}.Target"
