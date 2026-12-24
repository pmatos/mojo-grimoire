import MojoGrimoireProofs.Check.PlaceCases

/-!
What the checker does with an argument of a call, one case at a time:
whether its parameter takes it by value, how it is checked against the
parameter by its form, where it is located, which places the call
changes, and which places are read again once every argument is
evaluated. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A call that reads no getter late, and gives no view of a string, is
read late from where it is located. -/
theorem lateLocs_call (prog : Program) {f : Name} (args : List Expr) (h : lateGetter prog f = false)
    (noText : stringOp f = none) : lateLocs prog (.call f args) = locsOf prog (.call f args) := by
  have still (ps : List Place) : viewedLocs prog (.call f args) ps = pure ps := by
    unfold viewedLocs
    split <;> simp_all
  rw [lateLocs]; simp [h, still]

end MojoGrimoire.Check
