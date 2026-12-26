import MojoGrimoire.Core.ViewedLiterals
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.PointerInfer

/-!
Literals passed as views (#1225).

In `f([x], g(x))`, where `f` takes a view, the list `[x]` is made once every
argument is evaluated, and it reads `x` then. The call takes the literal as the
list that it is, and shows it to `f` once it is made
(`MojoGrimoire.Core.Param.viewsLiteral`). In `f(Span([x]), g(x))` the call of
`Span` makes the list in its turn.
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

/-- The list literal that the argument `e` is, where a view is expected
(`viewOfLiteral`). -/
def viewedLiteral? : Expr → Option Expr
  | .method (.deref x l) _ [] => if x == viewedLiteralName then some l else none
  | _ => none

/-- The arguments `es` for the parameters `prms`, a literal of which a
parameter reads a view given as the list that it is. -/
def listsViewed : List Param → List Expr → List Expr
  | prm :: prms, e :: es =>
    let given := (viewedLiteral? e).filter fun l => prm.viewsLiteral l
    given.getD e :: listsViewed prms es
  | _, es => es

/-- The inferred call `e` with the literals that it views as lists
(`listsViewed`), which are made once every argument is evaluated. -/
def TyEnv.lateLiterals (env : TyEnv) (prog : Program) (e : Expr) : Expr :=
  let viewed (es : List Expr) := es.any (viewedLiteral? · |>.isSome)
  match e with
  | .call f es =>
    if !viewed es then e else
    match callSig prog f with
    | .ok sig => .call f (listsViewed sig.params es)
    | _ => e
  | .method p m es =>
    if !viewed es then e else
    match (env.placeTy prog p).bind fun t => (methodSig prog t m es.length).toOption with
    | some sig => .method p m (listsViewed sig.params es)
    | none => e
  | .callValue t@(.fn ps _ _) c es => .callValue t c (listsViewed (fnParamList ps) es)
  | e => e

/-- The inferred `r` where the type `exp` is expected (`TyEnv.givenAs`), with
the literals that a call views as lists (`TyEnv.lateLiterals`). -/
def TyEnv.givenLate (env : TyEnv) (prog : Program) (exp : Ty) (r : Expr × Option Ty) : Expr × Option Ty :=
  let r := env.givenAs prog exp r
  (env.lateLiterals prog r.1, r.2)

end MojoGrimoire.Parse
