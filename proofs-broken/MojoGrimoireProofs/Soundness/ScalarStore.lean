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
    frame.positional.aligned aligned, fun b mem => by simpa using frame.allocated b mem, frame.noDeinit⟩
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

end MojoGrimoire.Soundness
