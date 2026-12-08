import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.Execution

/-!
Scalar root assignments replace both the stored value and the checker's
first binding of that name. Distinct locals retain their prior value.
Inspecting the old value can see a blank before its first initialization.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Updating the checker's first binding does not change the names in scope. -/
theorem setVar_names (new : VarState) (vars : List VarState) :
    (setVar.go new vars).map VarState.name = vars.map VarState.name := by
  induction vars with
  | nil => rfl
  | cons v rest ih =>
    simp only [setVar.go]
    split
    · rename_i eq
      simp [eq_of_beq eq]
    · simp [ih]

/-- A variable after a checker update is the new state, or another
variable, of another name, that was there before. -/
theorem mem_setVar {new : VarState} {vars : List VarState} (distinct : (vars.map VarState.name).Nodup)
    {u : VarState} (mem : u ∈ setVar.go new vars) : u = new ∨ (u ∈ vars ∧ u.name ≠ new.name) := by
  induction vars with
  | nil => simp [setVar.go] at mem
  | cons v rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    simp only [setVar.go] at mem
    split at mem
    · rename_i eq
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl rfl
      · refine .inr ⟨.tail _ mem, fun same => distinct.1 ?_⟩
        rw [eq_of_beq eq, ← same]
        exact List.mem_map_of_mem mem
    · rename_i ne
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr ⟨.head _, fun h => ne (by simp [h])⟩
      · rcases ih distinct.2 mem with h | ⟨mem, ne⟩
        · exact .inl h
        · exact .inr ⟨.tail _ mem, ne⟩

/-- Writing a variable's cell preserves agreement for the checker's
updated state of the variable. -/
theorem ScalarFrame.write {prog store vars env} (frame : ScalarFrame prog store vars env) {new : VarState}
    {loc w} (name : env.lookup new.name = some (varBinding loc new))
    (fits : ScalarCell new w) : ScalarFrame prog (store.set! loc w) (setVar.go new vars) env := by
  have here := lookup_mem name
  have valid : loc < store.size := frame.allocated _ here
  refine ⟨(setVar_names new vars).symm ▸ frame.names, (setVar_names new vars).symm ▸ frame.distinct,
    fun u mem => ?_, frame.apart, fun b mem => by simpa using frame.allocated b mem, frame.noDeinit⟩
  rcases mem_setVar frame.distinct mem with rfl | ⟨mem, ne⟩
  · exact ⟨loc, w, name, Array.getElem?_setIfInBounds_self_of_lt valid, .inl fits⟩
  · obtain ⟨loc', w', found, slot, cell⟩ := frame.lookupAny mem
    have other : loc' ≠ loc := apart_of_mem frame.apart (lookup_mem found) here ne
    exact ⟨loc', w', found, (Array.getElem?_setIfInBounds_ne (Ne.symm other)).trans slot, cell⟩

/-- Root inspection permits an allocated slot to be blank. -/
theorem inspectRoot {m : Machine} {loc w} (slot : m.store[loc]? = some w) :
    ReadOnly (inspectRef ⟨loc, []⟩) m w := by
  intro depth
  left
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.get]
  rfl

/-- Writing an allocated root gives precisely the store used by frame preservation. -/
theorem writeRoot {m : Machine} {loc old} (slot : m.store[loc]? = some old) (w : Value) :
    Executes (writeRef ⟨loc, []⟩ w) m (fun _ store => store = m.store.set! loc w) := by
  intro depth
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  simp [writeRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.set]
  exact ⟨rfl, rfl⟩

end MojoGrimoire.Soundness
