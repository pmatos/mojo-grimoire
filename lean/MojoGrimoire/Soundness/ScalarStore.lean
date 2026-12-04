import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.Execution

/-!
Scalar root assignments replace both the stored value and the checker's
first binding of that name. Distinct locals retain their prior value.
Inspecting the old value can see a blank before its first initialization.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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

/-- A write to a root outside this frame leaves the frame intact. -/
theorem ScalarFrame.writeOther {store vars env} (frame : ScalarFrame store vars env) {loc}
    (outside : ∀ b ∈ env, b.2.ref.loc ≠ loc) (w : Value) :
    ScalarFrame (store.set! loc w) vars env := by
  apply frame.keep
  intro b mem
  exact Array.getElem?_setIfInBounds_ne (Ne.symm (outside b mem))

/-- Writing an owned local preserves agreement for the checker's updated binding. -/
theorem ScalarFrame.write {store vars env} (frame : ScalarFrame store vars env) {new : VarState}
    {loc w} (name : env.lookup new.name = some (scalarBinding loc new.ty))
    (fits : ScalarCell new w) : ScalarFrame (store.set! loc w) (setVar.go new vars) env := by
  induction frame with
  | nil => simp at name
  | @cons v vars env here old tail fresh addr slot cell ih =>
    by_cases hit : v.name = new.name
    · have eq : scalarBinding here v.ty = scalarBinding loc new.ty := by
        simpa [List.lookup, hit] using name
      have locEq : here = loc := congrArg (·.ref.loc) eq
      have tyEq : v.ty = new.ty := congrArg Binding.ty eq
      subst here
      simp only [setVar.go, hit, BEq.rfl, ite_true, tyEq]
      exact .cons (tail.writeOther addr w) (fun u mem => hit ▸ fresh u mem) addr
        (Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp slot).choose) fits
    · have lookup : env.lookup new.name = some (scalarBinding loc new.ty) := by
        simpa [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hit)] using name
      have mem : (new.name, scalarBinding loc new.ty) ∈ env := by
        obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp lookup
        simp [eq]
      have other : here ≠ loc := Ne.symm (addr _ mem)
      simp only [setVar.go, beq_eq_false_iff_ne.mpr hit, Bool.false_eq_true, ite_false]
      apply ScalarFrame.cons (ih lookup) _ addr _ cell
      · intro u hu eq
        have hn := List.mem_map_of_mem (f := VarState.name) hu
        rw [setVar_names] at hn
        obtain ⟨prior, member, same⟩ := List.mem_map.mp hn
        exact fresh prior member (same.trans eq)
      · exact (Array.getElem?_setIfInBounds_ne (Ne.symm other)).trans slot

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
