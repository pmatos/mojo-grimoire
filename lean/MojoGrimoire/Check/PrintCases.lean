import MojoGrimoire.Check.Expr

/-!
What `print` does with an argument, one case at a time: a string literal is
written as it is, and any other value is checked by reference at a type it
writes; it checks no arguments when it has none, and otherwise its first,
marks it, and then the rest.

These lemmas characterize `printArg` and `printArgs` for proofs elsewhere,
which reach them through these cases and not by unfolding them
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `print` writes a string literal as it is. -/
theorem printArg_str (prog : Program) (t : String) : printArg prog (.str t) = pure () := by
  simp [printArg]

/-- `print` checks any other value but a string by reference. -/
theorem printArg_value (prog : Program) {e : Expr} (notStr : ∀ t, e ≠ .str t) :
    printArg prog e = (do
      let t ← checkExprAs prog true e true
      unless printable t do throw (CheckError.notPrintable t)) := by
  cases e <;> first | exact absurd rfl (notStr _) | simp [printArg]

/-- `print` checks no arguments when it is given none. -/
theorem printArgs_nil (prog : Program) : printArgs prog [] = pure [] := by
  rw [printArgs.eq_1]

/-- `print` checks its first argument, marks it, and then the rest. -/
theorem printArgs_cons (prog : Program) (e : Expr) (es : List Expr) :
    printArgs prog (e :: es) = (do
      printArg prog e
      pure ((← mark) :: (← printArgs prog es))) := by
  rw [printArgs.eq_2]

end MojoGrimoire.Check
