import MojoGrimoire.Check.OperandTy

/-!
The literals given to a parameter that takes a view `ref`, none of which it accepts, and
the error of each (#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the elements `es` of a literal convert to the type `t`, as far as their forms
tell: a number literal to any number or an `Optional` of one, a literal to a list when
its own elements convert, and any other element as its type says. Those of an empty literal tell nothing. -/
def literalHolds (prog : Program) (t : Ty) (es : List Expr) : CheckM (Option Bool) := do
  if es.isEmpty then return none
  let holds ← es.attach.mapM fun ⟨e, _⟩ => match e, t with
    | .list _ inner, .list u => literalHolds prog u inner
    | .int _, _ | .num (.literal _), _ => pure (match t with
      | .int | .num _ => some true
      | .string | .list _ => some false
      | _ => if (heldTy? prog t).any (· matches .int | .num _) then some true else none)
    | e, _ => do match ← operandTy prog e with
      | none => pure none
      | some u =>
        if implicitlyFits u t || heldTy? prog t == some u then pure (some true) else
        pure (if u matches .struct _ || t matches .struct _ then none else some false)
  pure (if holds.contains none then none else some (holds.all (· == some true)))

/-- Whether a literal of the elements `es` is given to a view that the parameter `prm`
takes `ref`. No initializer makes one from it, and `typing` has typed the elements then; a
literal whose elements do not convert to those of the view is no view of any kind. -/
def refusesLiteral (prog : Program) (fit : Fit) (prm : Param) (es : List Expr) (typing : CheckM Unit) :
    CheckM Bool := do
  let .listIter t (.view .inferred) := prm.ty | return false
  if prm.conv != .ref then return false
  match ← literalHolds prog t es with
  | none => pure false
  | some holds =>
    inTypePhase typing
    if holds then pure true else throw (fit.misfit (.typeMismatch prm.ty .unknown))

end MojoGrimoire.Check
