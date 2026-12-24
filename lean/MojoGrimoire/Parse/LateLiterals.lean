import MojoGrimoire.Parse.OverloadCalls

/-!
Literals passed as views whose elements a later argument changes (#1225).

In `f([x], g(x))`, where `f` takes a view, the list `[x]` is made once every
argument is evaluated, and it reads `x` then. A call in which `g(x)` changes
or moves `x` is outside the subset. The same call is inside it when `f`
takes a list.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The variables that the place `p` is read through. -/
def placeVars : Place → List Name
  | .var x => [x]
  | .field p _ | .transferred p => placeVars p
  | .index p i => placeVars p ++ exprVars i
  | .deref _ e => exprVars e

/-- The variables that the expression `e` names. -/
def exprVars : Expr → List Name
  | .place p | .transfer p | .copy p => placeVars p
  | .call _ es | .list _ es | .listInit _ es => listVars es
  | .method p _ es => placeVars p ++ listVars es
  | .callValue _ c es => exprVars c ++ listVars es
  | .unary _ a | .temp _ a | .withDrops a .. => exprVars a
  | .binary _ a b => exprVars a ++ exprVars b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The variables that the expressions `es` name. -/
def listVars : List Expr → List Name
  | [] => []
  | e :: es => exprVars e ++ listVars es
end

mutual
/-- The variables that the element `e` of a literal reads once the literal
is made: those of a place, of a subscript and of a call that returns a
reference. The value of any other call or operator, a written copy among
them, is made before. -/
def lateVars (prog : Program) (env : TyEnv) : Expr → List Name
  | .place p | .transfer p => placeVars p
  | .list _ es => lateListVars prog env es
  | e@(.method _ "__getitem__" _) => exprVars e
  | e => if env.refResult prog e then exprVars e else []

/-- The variables that the elements `es` of a literal read once it is made
(`lateVars`). -/
def lateListVars (prog : Program) (env : TyEnv) : List Expr → List Name
  | [] => []
  | e :: es => lateVars prog env e ++ lateListVars prog env es
end

/-- Whether the parameter `prm`, when there is one, lets a call change what
it is given. -/
def changing (prm : Option Param) : Bool :=
  prm.any fun p => p.conv == .mutable || p.conv == .ref

mutual
/-- The variables that evaluating the place `p` may change or move. -/
def placeChanges (prog : Program) (env : TyEnv) : Place → List Name
  | .var _ => []
  | .field p _ | .transferred p => placeChanges prog env p
  | .index p i => placeChanges prog env p ++ exprChanges prog env i
  | .deref _ e => exprChanges prog env e

/-- The variables that evaluating the expression `e` may change or move:
those of a place that it transfers, or passes to a `mut` or `ref`
parameter, the receiver of a method included. -/
def exprChanges (prog : Program) (env : TyEnv) : Expr → List Name
  | .place p | .copy p => placeChanges prog env p
  | .transfer p => placeVars p ++ placeChanges prog env p
  | .call f es => argChanges prog env ((callSig prog f).toOption.elim [] (·.params)) es
  | .method p m es =>
    let sig := (env.placeTy prog p).bind fun t => (methodSig prog t m es.length).toOption
    (if changing (sig.bind (·.self)) then placeVars p else []) ++ placeChanges prog env p ++
      argChanges prog env (sig.elim [] (·.params)) es
  | .callValue t c es =>
    exprChanges prog env c ++ argChanges prog env (match t with | .fn ps _ _ => fnParamList ps | _ => []) es
  | .list _ es | .listInit _ es => argChanges prog env [] es
  | .unary _ a | .temp _ a | .withDrops a .. => exprChanges prog env a
  | .binary _ a b => exprChanges prog env a ++ exprChanges prog env b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The variables that evaluating the arguments `es`, and passing them to
the parameters `prms`, may change or move. -/
def argChanges (prog : Program) (env : TyEnv) (prms : List Param) : List Expr → List Name
  | [] => []
  | e :: es => (if changing prms.head? then exprVars e else []) ++ exprChanges prog env e ++
      argChanges prog env prms.tail es
end

/-- A literal passed as a view that reads a variable which a later argument
changes is outside the subset. -/
def outsideLateLiteral := "a literal passed as a view, an element of which a later argument changes"

/-- Whether the argument `e` is a literal passed as a view, an element of
which one of the later arguments `rest` changes or moves (#1225). -/
def TyEnv.lateLiteral (env : TyEnv) (prog : Program) (e : Expr) (rest : List Expr) : Option String :=
  match e with
  | .method (.deref _ (.list _ es)) m [] =>
    let late := lateListVars prog env es
    if m == wholeSlice && (rest.flatMap (exprChanges prog env)).any late.contains then
      some outsideLateLiteral
    else none
  | _ => none

end MojoGrimoire.Parse
