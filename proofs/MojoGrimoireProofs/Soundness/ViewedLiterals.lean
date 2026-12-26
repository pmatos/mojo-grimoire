import MojoGrimoire.Check.SignatureForm
import MojoGrimoire.Interp.Operand
import MojoGrimoire.Soundness.Statement

/-!
A list literal that a call shows whole to a parameter (#1225) goes only to one that
takes a view. The covered programs have no such parameter.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A parameter that takes no view views no literal. -/
theorem viewsLiteral_plain {prm : Param} (noView : isView prm.ty = false) (e : Expr) : prm.viewsLiteral e = false := by
  have views (t : Ty) : viewsList t prm.ty = false := by
    unfold viewsList
    split
    · next h => rw [h] at noView; cases noView
    · rfl
  induction e using Param.viewsLiteral.induct with
  | case1 | case2 => simp only [Param.viewsLiteral, views]
  | case3 _ _ ih => simpa only [Param.viewsLiteral] using ih
  | case4 e one two three =>
    unfold Param.viewsLiteral
    split <;> first | rfl | (exfalso; first | exact one _ _ rfl | exact two _ _ _ _ _ rfl | exact three _ _ rfl)

/-- It is bound to what the argument names, and to no view of it. -/
theorem shownWhole_plain {prm : Param} (other : ∀ t k, prm.ty ≠ .listIter t (.view k)) (r : Ref) :
    shownWhole prm r = pure r := by
  unfold shownWhole
  split
  · next t k h => exact absurd h (other t k)
  · rfl

/-- A scalar parameter takes no view. -/
theorem scalar_noView {prm : Param} (scalar : scalarParam prm = true) : isView prm.ty = false := by
  rcases (scalarParam_parts scalar).2 with h | h <;> rw [h] <;> rfl

/-- The value of an argument for a parameter that takes no view keeps its type. -/
theorem viewedAs_plain (prog : Program) (fit : Fit) {prm : Param} (noView : isView prm.ty = false) (e : Expr) (t : Ty) :
    viewedAs prog fit prm e t = pure t := by
  have other : ∀ t k, prm.ty ≠ .listIter t (.view k) := fun t k h => by rw [h] at noView; cases noView
  unfold viewedAs
  simp only [viewsLiteral_plain noView, Bool.false_eq_true, ite_false]
  split
  · next t h => exact absurd h (other t _)
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false]

end MojoGrimoire.Soundness
