import MojoGrimoire.Soundness.ScalarLen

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
  intro d
  left
  have access : (inspectRef ⟨loc, []⟩).run {m with depth := d} = (.ok (.list es), {m with depth := d}) := by
    have state : (get : EvalM Machine) {m with depth := d} = (.ok {m with depth := d}, {m with depth := d}) := rfl
    simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.get]
    rfl
  change inspectRef _ _ = _ at access
  simp [readRef, bind, ExceptT.bind, StateT.bind, access, ExceptT.bindCont]
  rfl

/-- `len` of an initialized list variable reads a list, at every fuel,
and changes nothing. -/
theorem lenArg_list {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrame m.store vars env)
    (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) (j : Nat) :
    Executes (evalListArg prog j env (.place (.var x)) (elements := false)) m
      (fun w store => LenArg w ∧ Overwrites env m.store store) := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found)
  rw [name] at lookup
  have full := cell.full init
  rw [list] at full
  obtain ⟨es, rfl⟩ : ∃ es, w = .list es := by
    cases full with
    | scalar typed => cases typed
    | list => exact ⟨_, rfl⟩
  cases j with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [evalListArg]
    apply Executes.nested 1
    have read : ReadOnly (do readRef (← placeRef prog n env (.var x)) false) m (.list es) :=
      (readVariableRef lookup prog n m).bind (f := fun r => readRef r false) (readListRoot slot)
    exact read.executes.weaken fun _ _ ⟨eq, same⟩ => ⟨.inr ⟨es, eq⟩, same ▸ Overwrites.refl _ _⟩

end MojoGrimoire.Soundness
