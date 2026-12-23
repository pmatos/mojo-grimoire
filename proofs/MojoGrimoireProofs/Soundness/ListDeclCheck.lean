import MojoGrimoireProofs.Soundness.ScalarDeclCheck

/-!
Checking the declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]`
or `List[u]()`, with `u` an `Int` or a `Bool` and elements that are
expressions of the fragment. The literal is checked as the initializer of
the list: each element as an owned argument of the type `u`, then each
place it reads again once every element is evaluated. Success types every
element at `u`, and the declaration adds the list, initialized, to the
variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck

/-- An expression of the scalar fragment is no literal. -/
theorem literalPlaceLocs_of_opExpr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : literalPlaceLocs e = [] := by
  cases e <;> simp [opExpr, literalPlaceLocs] at h ⊢

theorem list_visible (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) :
    rejectTypeName prog (.list u) = pure () := by
  rcases elem with rfl | rfl <;> rfl

theorem list_declarable (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) :
    declarableTy prog (.list u) = true := by
  rcases elem with rfl | rfl <;> rfl

end MojoGrimoire.Soundness
