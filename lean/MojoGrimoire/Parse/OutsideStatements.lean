import MojoGrimoire.Parse.OutsideExpressions

/-!
The construct outside the subset that one statement holds in its own
expressions, once the types of a program are known. The walk over the statements
of a body is in `MojoGrimoire.Parse.SubsetTyped`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- An assignment to a member that nothing changes inspects only the value or the
type that it is named on. Validation rejects the assignment itself
(`MojoGrimoire.Check.fixedMember`, `MojoGrimoire.Check.lackedOf?`). -/
def TypedScope.assigned (sc : TypedScope) (env : TyEnv) : Place → Place
  | p@(.field q m) =>
    if (env.placeTy sc.prog q).any (MojoGrimoire.Check.fixedMember sc.prog · m) ||
        (env.typeMemberOutside sc.prog q m none).isSome then q else p
  | .index p@(.field ..) i => .index (sc.assigned env p) i
  | p => p

/-- A write to a field or an element of an operator's result, which the
model has no location for (#238). -/
def outsideOperatorWrite := "a write to a field or element of an operator's result"

/-- Whether the place `p` lies in the result of an operator. -/
def inOperatorResult : Place → Bool
  | .deref _ (.binary ..) | .deref _ (.unary ..) | .deref _ (.withDrops (.binary ..) ..) => true
  | .field p _ | .index p _ | .transferred p => inOperatorResult p
  | _ => false

/-- The exclusion of a write to the place `p`, if any (`outsideOperatorWrite`).
The whole result of an operator is no place that a statement can write. -/
def writeOutside (p : Place) : Option String :=
  if !(p matches .deref ..) && inOperatorResult p then some outsideOperatorWrite else none

/-- The first construct outside the subset in the inferred statement `st`,
but in the blocks it holds. -/
def Stmt.ownTypedOutside (sc : TypedScope) (env : TyEnv) : Stmt → Option String
  | .decl _ (.listIter _ (.view _)) none => some outsideLateView
  | .decl _ t init => pointersOutside t <|> init.bind env.heldCopyOutside <|> init.bind (Expr.typedOutside sc env)
  | .ret init => init.bind (Expr.typedOutside sc env)
  | .refDecl _ e => refBindingOutside sc.prog env e <|> used e
  | .expr e@(.call f (.place p :: rest)) =>
    if augOps.any (·.1 == f) then
      writeOutside p <|> Expr.typedOutside sc env (.call f (.place (sc.assigned env p) :: rest))
    else Expr.typedOutside sc env e
  | .expr e | .discard e => env.pointerValueOutside e <|> used (resultUnused e)
  | .assign p e =>
    writeOutside p <|> env.pointerAssignOutside p e <|> (Place.typedOutside sc env (sc.assigned env p)).1 <|>
      if p matches .var _ && (env.placeTy sc.prog p).isNone then used e else Expr.typedOutside sc env e
  | .print args => Expr.listTypedOutside sc env (args.filter fun e => (memberValueOutside sc.prog e).isNone)
  | .ifElse c _ _ | .whileLoop c _ => Expr.typedOutside sc env c
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => none
where
  /-- What is outside the subset in `e`, which the statement does not keep. -/
  used (e : Expr) : Option String :=
    if (memberValueOutside sc.prog e).isSome then none else Expr.typedOutside sc env e

end MojoGrimoire.Parse
