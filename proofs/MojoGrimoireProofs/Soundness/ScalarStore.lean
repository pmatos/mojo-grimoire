import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.Execution

/-!
Scalar root assignments replace both the stored value and the checker's
first binding of that name. A variable that may change shares its cell
with no other variable that is no reference, so the others retain their
prior value; a reference into the cell sees the new value, of the same
type. Inspecting the old value can see a blank before its first
initialization.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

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

/-- Updating the checker's first binding of a name with a state of the same
type and access keeps the names, types and access of the variables. -/
theorem setVar_aligned {new : VarState} :
    ∀ {vars : List VarState}, (∀ v ∈ vars, v.name = new.name → v.ty = new.ty ∧ v.access = new.access) →
      Aligned vars (setVar.go new vars)
  | [], _ => rfl
  | v :: rest, same => by
    simp only [setVar.go]
    split
    · rename_i eq
      obtain ⟨ty, access⟩ := same v (.head _) (eq_of_beq eq)
      simp [Aligned, bindingKey, eq_of_beq eq, ty, access]
    · have tail : Aligned rest (setVar.go new rest) := setVar_aligned fun u mem => same u (.tail _ mem)
      simp only [Aligned, List.map_cons, List.cons.injEq, true_and]
      exact tail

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
