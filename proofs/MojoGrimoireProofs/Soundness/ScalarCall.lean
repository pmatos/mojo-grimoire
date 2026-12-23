import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.StructCallCheck

/-!
An expression statement that is no place evaluates its expression and
discards the result. Calls, `len` and `print` included, still run in the
mode that discards their result, and other scalar expressions evaluate
normally before their value is destroyed. A place is only located, and an
element evaluates its index to be located. When every function is safe to call with less fuel,
any writes replace scalars of the caller's variables with scalars of the
same types. The frame holds after the statement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- An expression statement that is neither a place nor `p^` keeps the
scope and the postcondition of its value evaluation, because destroying
that result changes no cell. -/
theorem execExprStmt {prog : Program} {e refs env m fuel t} {P : Array Value → Prop}
    (place : ∀ p, e ≠ .place p) (transfer : ∀ p, e ≠ .transfer p)
    (evaluated : ∀ k < fuel, Executes (evalResult prog k env e true) m
      (fun r store => Returns t r ∧ P store)) :
    Executes (execStmt prog fuel refs env (.expr e)) m (fun env' store => env' = env ∧ P store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt_expr_other prog (n + 1) refs env place transfer]
    apply Executes.nested 1
    apply (evaluated n (Nat.lt_succ_self n)).bind
    rintro r s ⟨returned, grown⟩
    obtain ⟨v, rfl, typed⟩ := returned
    simp only [Result.owned]
    apply (destroy_returned (r := .value v) ⟨v, rfl, typed⟩ prog n s).bind
    intro _ _ same
    exact Executes.pure ⟨rfl, same ▸ grown⟩

/-- A call on a line of its own discards the result and keeps the
effect of the call, including any writes to borrowed fields. -/
theorem execDiscardedCall {prog : Program} {f : Name} {args : List Expr} {env m fuel}
    {P : Array Value → Prop}
    (discarded : ∀ k < fuel, Executes (evalCall prog k env (.call f args) [] [] [] true) m
      (fun r store => r = .value .none ∧ P store)) :
    Executes (execStmt prog fuel false env (.expr (.call f args))) m
      (fun inner store => inner = env ∧ P store) := by
  have result : ∀ k < fuel, Executes (evalResult prog k env (.call f args) true) m
      (fun r store => Returns .noneType r ∧ P store) := by
    intro k lt
    cases k with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult]
      exact ((discarded k (by omega)).weaken fun r _ ⟨hNone, grown⟩ =>
        ⟨show Returns .noneType r from ⟨.none, hNone, .inl ⟨rfl, rfl⟩⟩, grown⟩).nested 1
  exact execExprStmt (refs := false) (place := fun p h => by cases h)
    (transfer := fun p h => by cases h) result

end MojoGrimoire.Soundness
