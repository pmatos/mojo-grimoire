import MojoGrimoire.Soundness.ScalarLen
import MojoGrimoire.Soundness.ScalarStore

/-!
The standard library's `len` of a list variable. It locates the
variable and reads the list in its cell without its elements, and gives
its length; nothing changes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The root of a cell that holds a list can be read without its elements,
at every depth, without changing the machine. -/
theorem readListRoot {m : Machine} {loc : Nat} {es : List Value} (slot : m.store[loc]? = some (.list es)) :
    ReadOnly (readRef ⟨loc, []⟩ (elements := false)) m (.list es) := by
  unfold readRef
  exact (inspectRoot slot).bind (ReadOnly.pure _ _)

/-- An initialized list variable holds a list of complete scalars at its root. -/
theorem ScalarFrame.lookupList {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrame prog m.store vars env)
    (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) :
    ∃ loc es, env.lookup x = some (varBinding loc v) ∧ m.store[loc]? = some (.list es) ∧
      ∀ w ∈ es, ScalarValue u w := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ :=
    frame.lookupLocal (List.mem_of_find?_eq_some found) (fun S h => by rw [list] at h; cases h)
  rw [name] at lookup
  have full := cell.full init
  rw [list] at full
  cases full with
  | scalar typed => cases typed
  | list _ typed => exact ⟨loc, _, lookup, slot, typed⟩

/-- The argument of `len` that is an initialized list variable reads, at
every fuel and without changing the machine, the list in the variable's
cell. -/
theorem lenArg_list {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrame prog m.store vars env)
    (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) :
    ∃ loc es, env.lookup x = some (varBinding loc v) ∧ m.store[loc]? = some (.list es) ∧
      ∀ j, ReadOnly (evalListArg prog j env (.place (.var x)) (elements := false)) m (.list es) := by
  obtain ⟨loc, es, lookup, slot, _⟩ := frame.lookupList found list init
  refine ⟨loc, es, lookup, slot, fun j => ?_⟩
  cases j with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [evalListArg]
    exact ((readVariableRef lookup prog n m).bind (f := fun r => readRef r false) (readListRoot slot)).nested 1

/-- A list has a length. -/
theorem lenOf_list (es : List Value) : ∀ v : Value, v = .list es → ∃ k, lenOf v = some k := by
  rintro _ rfl
  exact ⟨es.length, rfl⟩

end MojoGrimoire.Soundness
