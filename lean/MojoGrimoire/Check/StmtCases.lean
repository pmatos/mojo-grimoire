import MojoGrimoire.Check.Stmt

/-!
Characterization lemmas for the checking of statements
(`MojoGrimoire.Check.checkSimple`), one case at a time
(ADR-2026-12-04-1042). A proof elsewhere reaches the checker through these
lemmas, never through the definition of the function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- An assignment to a variable `x` never rejects because its value reads
`x` as the left operand of a binary operator: the place `x` has plain
indices, so `rejectBinarySelf` leaves `x` to `checkIndices`, which finds no
index. -/
theorem rejectBinarySelf_var (prog : Program) (x : Name) (e : Expr) :
    rejectBinarySelf prog (.var x) e = pure () := by
  cases e with
  | binary _ lhs _ =>
    cases lhs <;>
      simp only [rejectBinarySelf, plainIndices, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
  | int _ | bool _ | str _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
  | unary _ _ | list _ _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ => rfl

end MojoGrimoire.Check
