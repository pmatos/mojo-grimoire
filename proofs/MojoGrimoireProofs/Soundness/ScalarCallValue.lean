import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.StructCall
import MojoGrimoireProofs.Soundness.StructArgs

/-!
A call evaluates its arguments in order and reads them from the store
the last one leaves. It binds scalar values to fresh cells, borrows
distinct caller cells for mutable scalars, and borrows struct values
from temporaries or places in the caller's store. Read-only struct
borrows may overlap. Given safety at smaller fuel, only the mutable
scalars can change among the caller's cells after argument evaluation.
The call returns a value of the declared type or destroys the result
when the call is a statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Destroying `None` changes nothing. -/
theorem destroy_none (prog : Program) (fuel : Nat) (m : Machine) :
    Executes (destroy prog fuel .none) m (fun _ store => store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [destroy.eq_def]
    change Executes (nested 3 (pure ())) m _
    exact Executes.nested 3 (Executes.pure (a := ()) rfl)

/-- Destroying a value that a function returns changes nothing. -/
theorem destroy_returned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (fuel : Nat)
    (m : Machine) : Executes (destroy prog fuel r.owned) m (fun _ store => store = m.store) := by
  obtain ⟨v, rfl, none | scalar⟩ := typed
  · rw [none.1]
    exact destroy_none prog fuel m
  · exact (destroyScalar scalar prog fuel m).executes.weaken fun _ _ h => h.2

/-- The variables of `env` that the arguments `args` pass to the `mut`
parameters among `params`. -/
def mutBindings (env : Env) (args : List Expr) (params : List Param) : Env :=
  env.filter fun b => (mutNames args params).contains b.1

/-- The variables a call passes `mut` are variables of the caller. -/
theorem mutBindings_sub (env : Env) (args : List Expr) (params : List Param) :
    ∀ b ∈ mutBindings env args params, b ∈ env :=
  fun _ mem => (List.mem_filter.mp mem).1

/-- Evaluating a call as a result charges one step before the call
itself. The same rule handles functions and both kinds of construction. -/
theorem evalResult_call {prog env f args fuel m post}
    (step : ∀ n, n + 1 < fuel → Executes (evalCall prog (n + 1) env (.call f args) [] [] [] false) m post) :
    ∀ k ≤ fuel, Executes (evalResult prog k env (.call f args)) m post
  | 0, _ => Executes.out _ _
  | 1, _ => constructResult (by rw [evalCall]; exact Executes.out _ _)
  | n + 2, le => constructResult (step n le)

end MojoGrimoire.Soundness
