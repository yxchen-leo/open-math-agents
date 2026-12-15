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

/-- Shared elaboration may replace a numeral or CharZero instance by the identical
    proof from a different namespace. Expand only the closed proof itself. -/
def expandClosed (cs : Array ConstantInfo) (e : Expr) : IO Expr := do
  let mut x := e
  for c in cs do
    if let .thmInfo p := c then
      if (p.type.isAppOf `Nat.AtLeastTwo || p.type.isAppOf `CharZero) &&
          p.levelParams.isEmpty && !p.value.hasMVar && !p.value.hasFVar &&
          !p.value.hasLooseBVars then
        let y := x.replace fun t => if t == mkConst p.name then some p.value else none
        if !Expr.equal y x then
          IO.println s!"inlined closed proof: {p.name} : {p.type}"
          x := y
  return x

/-- Module-local macro scopes on recursively generated binders depend on
    the file name. Keep all annotations, constants and de Bruijn indices. -/
partial def unmarkBinders (e : Expr) : Expr :=
  match e with
  | .app f a => .app (unmarkBinders f) (unmarkBinders a)
  | .forallE n t b i => .forallE n.eraseMacroScopes (unmarkBinders t) (unmarkBinders b) i
  | .lam n t b i => .lam n.eraseMacroScopes (unmarkBinders t) (unmarkBinders b) i
  | .letE n t v b i => .letE n.eraseMacroScopes (unmarkBinders t) (unmarkBinders v)
      (unmarkBinders b) i
  | .proj n i a => .proj n i (unmarkBinders a)
  | .mdata m a => .mdata m (unmarkBinders a)
  | _ => e

def exactBody (r s : Array ConstantInfo) (label : String) (a b : Expr) : IO Unit := do
  if Expr.equal a b then compareExpr label a b
  else
    let x ← expandClosed r a
    let y ← expandClosed s b
    if Expr.equal x y then compareExpr label x y
    else
      IO.println s!"stripping macro scopes from binder names in {label}"
      compareExpr label (unmarkBinders x) (unmarkBinders y)

def compareDecl (r s : Array ConstantInfo) (n : Name) : IO Unit := do
  let a ← lookupDecl r n
  let b ← lookupDecl s n
  unless a.levelParams == b.levelParams do
    throw <| IO.userError s!"universe mismatch: {n}"
  compareExpr s!"type of {n}" a.type b.type
  match a, b with
  | .defnInfo x, .defnInfo y =>
    exactBody r s s!"body of {n}" x.value y.value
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


/-- A local private definition is mangled with its source module. Its full
    body is compared before the two private names may be identified. -/
def logName (cs : Array ConstantInfo) (expected : Name) : IO ConstantInfo := do
  let matching := cs.filter fun x =>
    x.name == expected || privateToUserName? x.name == some expected
  unless matching.size = 1 do
    throw <| IO.userError s!"not a unique definition of {expected}"
  return matching[0]!

unsafe def main (args : List String) : IO Unit := do
  let [reference, solution, id] := args
    | throw <| IO.userError "usage: CompareTowers.lean reference.olean solution.olean oeis-a225053"
  let ns := ("OMA.S_" ++ id.replace "-" "_").toName
  let r ← loadDecls reference
  let s ← loadDecls solution
  let defs : List String ← match id with
    | "oeis-a225053" => pure ["tower"]
    | "oeis-a225064" => pure ["tower","fracTower","digit"]
    | "mo-140261" => pure ["f"]
    | "oeis-a159825" => pure ["cf"]
    | "oeis-a193178" | "oeis-a194348" => pure ["x"]
    | "oeis-a073226" | "oeis-a073227" | "mo-363011" | "oeis-a220781" |
      "mo-409244" | "mo-438294" | "mo-94626" | "mo-393261" => pure []
    | _ => throw <| IO.userError "unexpected statement"
  for n in defs do compareDecl r s (.str ns n)
  let .thmInfo original ← lookupDecl r (.str ns "main")
    | throw <| IO.userError "missing original problem"
  let .defnInfo target ← lookupDecl s (.str ns "Target")
    | throw <| IO.userError "missing target"
  unless original.levelParams == target.levelParams && target.type == mkSort .zero do
    throw <| IO.userError "bad target definition"
  let mut body := target.value
  if id == "mo-393261" then
    let n : Name := .str ns "LogarithmsConjecture"
    let .defnInfo a ← logName r n | throw <| IO.userError "missing original private definition"
    let .defnInfo b ← logName s n | throw <| IO.userError "missing auxiliary definition"
    unless a.levelParams.isEmpty && b.levelParams.isEmpty do
      throw <| IO.userError "unexpected universe"
    compareExpr s!"type of {n}" a.type b.type
    compareExpr s!"value of {n}" a.value b.value
    IO.println s!"identical helper definition: {a.name} = {b.name}"
    body := body.replace fun e => if e == mkConst b.name then some (mkConst a.name) else none
  exactBody r s s!"{ns}.main vs Target" original.type body
  IO.println s!"identical: type of {ns}.main = body of {ns}.Target"
