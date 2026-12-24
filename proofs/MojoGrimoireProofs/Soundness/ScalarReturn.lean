import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarScope

/-!
A `return` in a scalar body. It computes its value: an owned variable is
moved out of its cell, which is left blank, a `read` or `mut` parameter
is read, and any other expression is evaluated, and may call a function,
which overwrites the store. It then destroys the owned locals and leaves the body with the
value. Each step changes only the cells of the body's variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Moving the value out of a complete scalar local gives that value, and
changes only cells of the body's variables. -/
theorem takeScalar {m : Machine} {env : Env} {loc : Nat} {t : Ty} {w : Value} {ret}
    (bindings : CleanupBindings prog m.store env) (owners : Owners env) {entry : Name × Binding}
    (mem : entry ∈ env) (binding : entry.2 = scalarBinding loc t)
    (slot : m.store[loc]? = some w) (typed : ScalarValue t w) :
    Executes (take (scalarBinding loc t).ref) m (fun v store => v = w ∧
      CleanupBindings prog store env ∧ Confined env env m.store store) ret := by
  have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨entry, mem, by rw [binding]; rfl⟩
  have read : ReadOnly (readRef (scalarBinding loc t).ref) m w := by
    apply readSlot (t := t) _ typed
    simp [slotAt, scalarBinding, slot, Value.part]
  have cleared := bindings.clear owners mem (by rw [binding]; rfl)
    (by rw [binding]; exact (getElem?_eq_some_iff.mp slot).choose)
  rw [binding] at cleared
  unfold take
  apply read.bindExec
  change Executes (writeRef ⟨loc, []⟩ w.blank >>= fun _ => pure w) m _ ret
  apply (writeRoot slot w.blank).noReturn.bind
  intro _ state stored
  rw [typed.blank] at stored
  exact Executes.pure ⟨rfl, stored ▸ cleared, stored ▸ Confined.set .uninit named fun s fs eq => by
    rw [slot] at eq
    cases Option.some.inj eq
    cases typed⟩

end MojoGrimoire.Soundness
