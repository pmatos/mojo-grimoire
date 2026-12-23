import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.CallFrame

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one, of a variable that may change; no other cell changes, except that a call on the right side
may add cells and overwrite the scalars of variables passed `mut`, and a
list change there, such as `xs.pop()`, may rewrite the cell of its list
local. Initializing a formerly blank slot skips destruction;
overwriting a complete scalar destroys its former value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Destroying the scalars of a list, one by one, changes nothing. -/
theorem destroyScalars {u : Ty} (prog : Program) (fuel : Nat) (m : Machine) :
    ∀ es : List Value, (∀ w ∈ es, ScalarValue u w) → ReadOnly (es.forM (destroy prog fuel)) m ()
  | [], _ => ReadOnly.pure _ _
  | w :: es, typed => by
    rw [List.forM]
    exact (destroyScalar (typed w (.head _)) prog fuel m).bind
      (destroyScalars prog fuel m es fun x mem => typed x (.tail _ mem))

/-- The state of a scalar local after its declaration. -/
def scalarLocal (x : Name) (t : Ty) (hasValue : Bool) : VarState :=
  ⟨x, t, .owned, if hasValue then [] else [[]], [], if hasValue then [[]] else [], [], []⟩

/-- An uninitialized local has a blank representation. -/
theorem blankLocal {t : Ty} (ty : LocalTy t) (prog : Program) (fuel : Nat)
    (m : Machine) : ReadOnly (blankOf prog fuel t) m .uninit := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => rcases ty with (rfl | rfl) | ⟨u, rfl, -⟩ <;> exact ReadOnly.pure _ _

end MojoGrimoire.Soundness
