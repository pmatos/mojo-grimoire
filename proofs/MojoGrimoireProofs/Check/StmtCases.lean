import MojoGrimoire.Check.Stmt

/-!
Characterization lemmas for the checking of statements
(`MojoGrimoire.Check.checkSimple`), one case at a time
(ADR-2026-12-04-1042). A proof elsewhere reaches the checker through these
lemmas, never through the definition of the function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The value of `return e` is checked as any other expression unless `e`
is a variable. -/
theorem checkReturnValue_other (prog : Program) {e : Expr} (other : ∀ x, e ≠ .place (.var x)) :
    checkReturnValue prog e = checkExpr prog e := by
  unfold checkReturnValue
  split
  · exact absurd rfl (other _)
  · rfl

/-- A variable target is no subscript of a prelude name, so rejecting one
passes it. -/
theorem rejectSubscriptTarget_var (prog : Program) (x : Name) :
    rejectSubscriptTarget prog (.var x) = pure () := rfl

end MojoGrimoire.Check
