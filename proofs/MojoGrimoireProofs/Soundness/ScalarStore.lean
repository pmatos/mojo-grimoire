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

/-- Two variables of a frame of the same name are the same variable. -/
theorem ScalarFrame.same_name {prog store vars env} (frame : ScalarFrame prog store vars env)
    {v w : VarState} (hv : v ∈ vars) (hw : w ∈ vars) (same : v.name = w.name) : v = w := by
  have distinct := frame.distinct
  clear frame
  induction vars with
  | nil => simp at hv
  | cons u rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hv with ev | inv <;> rcases List.mem_cons.mp hw with ew | inw
    · rw [ev, ew]
    · exact absurd (by rw [← ev, same]; exact List.mem_map_of_mem inw) distinct.1
    · exact absurd (by rw [← ew, ← same]; exact List.mem_map_of_mem inv) distinct.1
    · exact ih inv inw distinct.2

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

/-- Writing the cell of a variable that may change preserves agreement for
the checker's updated state of the variable, of the same type and access. -/
theorem ScalarFrame.write {prog store vars env} (frame : ScalarFrame prog store vars env) {new : VarState}
    {loc w} (name : env.lookup new.name = some (varBinding loc new))
    (same : ∀ v ∈ vars, v.name = new.name → v.ty = new.ty ∧ v.access = new.access)
    (writable : new.access ≠ .readOnly)
    (fits : ScalarCell new w) : ScalarFrame prog (store.set! loc w) (setVar.go new vars) env := by
  have here := lookup_mem name
  have valid : loc < store.size := frame.allocated _ here
  have aligned := setVar_aligned same
  obtain ⟨e, he, named⟩ := List.mem_map.mp (frame.names.mem_iff.mpr (List.mem_map_of_mem here))
  replace named : e.name = new.name := named
  obtain ⟨-, oldAccess⟩ := same e he named
  refine ⟨(setVar_names new vars).symm ▸ frame.names, (setVar_names new vars).symm ▸ frame.distinct,
    fun u mem access => ?_, fun u mem access => ?_, frame.apart.aligned aligned, frame.refs.aligned aligned,
    frame.positional.aligned aligned, fun b mem => by simpa using frame.allocated b mem, frame.noDeinit, frame.structs⟩
  · rcases mem_setVar frame.distinct mem with rfl | ⟨mem, ne⟩
    · exact ⟨⟨loc, []⟩, w, name, by rw [partAt_root]; exact Array.getElem?_setIfInBounds_self_of_lt valid,
        .inl ⟨rfl, fits⟩⟩
    · obtain ⟨r, w', found, slot, cell⟩ := frame.lookupAny mem access
      have other : loc ≠ r.loc := frame.apart_root he mem (named ▸ Ne.symm ne) (oldAccess ▸ writable)
        (by rw [named]; exact name) found rfl rfl rfl
      have keep : (store.set! loc w)[r.loc]? = store[r.loc]? := Array.getElem?_setIfInBounds_ne other
      refine ⟨r, w', found, by simpa only [partAt, keep] using slot, ?_⟩
      rcases cell with cell | ⟨cell, s, fs, root⟩
      · exact .inl cell
      · exact .inr ⟨cell, s, fs, keep.trans root⟩
  · rcases mem_setVar frame.distinct mem with rfl | ⟨mem, -⟩
    · exact absurd fits.access access
    · exact frame.refBindings u mem access

/-- Writing the cell of a variable of the frame that may change preserves
agreement for the checker's updated state of it, of the same name, type
and access. -/
theorem ScalarFrame.writeVar {prog store vars env} (frame : ScalarFrame prog store vars env)
    {old new : VarState} (member : old ∈ vars) (name : new.name = old.name) (type : new.ty = old.ty)
    (access : new.access = old.access) (writable : old.access ≠ .readOnly) {loc w}
    (lookup : env.lookup new.name = some (varBinding loc new)) (fits : ScalarCell new w) :
    ScalarFrame prog (store.set! loc w) (setVar.go new vars) env := by
  refine frame.write lookup (fun v hv eq => ?_) (access ▸ writable) fits
  rw [frame.same_name hv member (eq.trans name)]
  exact ⟨type.symm, access.symm⟩

/-- Root inspection permits an allocated slot to be blank. -/
theorem inspectRoot {m : Machine} {loc w} (slot : m.store[loc]? = some w) :
    ReadOnly (inspectRef ⟨loc, []⟩) m w := by
  intro depth
  left
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.get, Value.follow]
  rfl

/-- Writing an allocated root gives precisely the store used by frame preservation. -/
theorem writeRoot {m : Machine} {loc old} (slot : m.store[loc]? = some old) (w : Value) :
    Executes (writeRef ⟨loc, []⟩ w) m (fun _ store => store = m.store.set! loc w) := by
  intro depth writable
  unfold writeRef
  rw [runReadBind, runGet]
  simp only [show m.book.readOnly = [] from writable, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [runReadBind, runGet]
  simp only [slot]
  exact ⟨⟨rfl, writable⟩, rfl⟩

end MojoGrimoire.Soundness
