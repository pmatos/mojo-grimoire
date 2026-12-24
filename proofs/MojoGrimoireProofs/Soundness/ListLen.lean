import MojoGrimoireProofs.Soundness.ScalarLen
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
The standard library's `len` of a list variable that is no reference. It locates the
variable and reads the list in its cell without its elements, and gives
its length; nothing changes.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The argument of `len` that is an initialized list variable reads, at
every fuel and without changing the machine, the list in the variable's
cell. -/
theorem lenArg_list {parts} {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrameAt parts prog m.store vars env building)
    (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) :
    ∃ loc es cap, (∃ conv, env.lookup x = some (varBinding loc v conv)) ∧ m.store[loc]? = some (.list es cap) ∧
      ∀ j, ReadOnly (evalListArg prog j env (.place (.var x)) (elements := false)) m (.list es cap) := by
  obtain ⟨loc, es, cap, ⟨_, lookup⟩, slot, _⟩ := frame.lookupList found access list init
  refine ⟨loc, es, cap, ⟨_, lookup⟩, slot, fun j => ?_⟩
  cases j with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [evalListArg]
    exact ((variableResult lookup prog n m).bind (f := fun r => r.read false) (readListRoot slot)).nested 1

/-- A list has a length. -/
theorem lenOf_list (es : Storage Value) (cap : Nat) : ∀ v : Value, v = .list es cap → ∃ k, lenOf v = some k := by
  rintro _ rfl
  exact ⟨es.length, rfl⟩

end MojoGrimoire.Soundness
