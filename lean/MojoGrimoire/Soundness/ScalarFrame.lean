import MojoGrimoire.Soundness.ScalarOperand

/-!
Scalar frames pair the checker's list of local variables with the
interpreter's environment in binding order. Each owned local has one
allocated root slot. Fresh locations keep an update from changing any
other variable, including one that happens to hold a blank.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An owned scalar binding allocated at the root of a fresh store cell. -/
def scalarBinding (loc : Nat) (t : Ty) : Binding := ⟨⟨loc, []⟩, true, t, false⟩

/-- A scalar cell is blank or complete. Definite initialization and definite
emptiness each restrict the choice made by the current path. -/
structure ScalarCell (v : VarState) (w : Value) : Prop where
  owned : v.access = .owned
  scalar : v.ty = .int ∨ v.ty = .bool
  fits : w = .uninit ∨ ScalarValue v.ty w
  full : initialized v.uninit [] = true → ScalarValue v.ty w
  empty : initialized v.held [] = true → w = .uninit

/-- The matching lists of locals and their allocated cells. -/
inductive ScalarFrame (store : Array Value) : List VarState → Env → Prop where
  | nil : ScalarFrame store [] []
  | cons {v vars env loc w} (tail : ScalarFrame store vars env)
      (name : ∀ u ∈ vars, u.name ≠ v.name) (addr : ∀ b ∈ env, b.2.ref.loc ≠ loc)
      (slot : store[loc]? = some w) (cell : ScalarCell v w) :
      ScalarFrame store (v :: vars) ((v.name, scalarBinding loc v.ty) :: env)

/-- Looking up any checker local finds its own slot in the store. -/
theorem ScalarFrame.lookup {store vars env} (frame : ScalarFrame store vars env)
    {v : VarState} (mem : v ∈ vars) :
    ∃ loc w, env.lookup v.name = some (scalarBinding loc v.ty) ∧
      store[loc]? = some w ∧ ScalarCell v w := by
  induction frame with
  | nil => simp at mem
  | cons tail fresh addr slot cell ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, by simp, slot, cell⟩
    · obtain ⟨loc, w, lookup, old, fits⟩ := ih mem
      exact ⟨loc, w, by simp [List.lookup, beq_eq_false_iff_ne.mpr (fresh _ mem), lookup], old, fits⟩

/-- All the local cells are at different addresses. -/
theorem ScalarFrame.separate {store vars env} (frame : ScalarFrame store vars env) :
    (env.filter (·.2.owned)).Pairwise (fun a b => a.2.ref.loc ≠ b.2.ref.loc) := by
  induction frame with
  | nil => exact .nil
  | cons tail fresh addr slot cell ih =>
    simp only [List.filter_cons, scalarBinding, ite_true]
    exact .cons (fun a mem => Ne.symm (addr a (List.mem_filter.mp mem).1)) ih

/-- A complete scalar value has its core type for every program. -/
theorem ScalarValue.valueAt {t w} (hv : ScalarValue t w) (prog : Program) : ValueAt prog t w := by
  cases hv <;> constructor

/-- Scalar values have no independently live fields. Agreement at all live
roots suffices for the expression induction. -/
theorem ScalarFrame.agrees {s : Check.State} {env m} (frame : ScalarFrame m.store s.vars env)
    (prog : Program) : FrameAgrees prog (fun _ p => p = []) s env m := by
  constructor
  · intro v mem p root _
    subst p
    obtain ⟨loc, w, name, slot, cell⟩ := frame.lookup mem
    refine ⟨_, w, name, rfl, ?_, ?_⟩
    · simp [slotAt, scalarBinding, slot, Value.get]
    · constructor
      · rcases cell.fits with rfl | hv
        · exact .blank _
        · exact .full (hv.valueAt prog)
      · exact fun init => (cell.full init).valueAt prog
      · intro _ empty
        rw [cell.empty empty]
        rfl
  · intro v mem _
    obtain ⟨loc, w, name, slot, cell⟩ := frame.lookup mem
    exact ⟨_, name, rfl, rfl, rfl, (getElem?_eq_some_iff.mp slot).choose⟩
  · exact frame.separate

/-- Updating the store preserves the frame whenever its own cells are unchanged. -/
theorem ScalarFrame.keep {store other vars env} (frame : ScalarFrame store vars env)
    (same : ∀ b ∈ env, other[b.2.ref.loc]? = store[b.2.ref.loc]?) : ScalarFrame other vars env := by
  induction frame with
  | nil => exact .nil
  | cons tail fresh addr slot cell ih =>
    apply ScalarFrame.cons (ih fun b mem => same b (.tail _ mem)) fresh addr _ cell
    exact (same _ (.head _)).trans slot

/-- Each address in an executable scalar environment exists in its store. -/
theorem ScalarFrame.allocated {store vars env} (frame : ScalarFrame store vars env)
    {b : Name × Binding} (mem : b ∈ env) : b.2.ref.loc < store.size := by
  induction frame with
  | nil => simp at mem
  | cons tail fresh addr slot cell ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (getElem?_eq_some_iff.mp slot).choose
    · exact ih mem

/-- A store that keeps every cell of the frame's store keeps the frame. -/
theorem ScalarFrame.extend {store other vars env} (frame : ScalarFrame store vars env)
    (ext : Extends store other) : ScalarFrame other vars env :=
  frame.keep fun _ mem => ext.same _ (frame.allocated mem)

/-- The old addresses remain allocated and unchanged when a new local is allocated. -/
theorem ScalarFrame.push {store vars env} (frame : ScalarFrame store vars env) (w : Value) :
    ScalarFrame (store.push w) vars env := by
  apply frame.keep
  intro b mem
  simp [Array.getElem?_push, Nat.ne_of_lt (frame.allocated mem)]

/-- Allocating at the end of the store extends the matching frame. -/
theorem ScalarFrame.declare {store vars env v w} (frame : ScalarFrame store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ v.name) (cell : ScalarCell v w) :
    ScalarFrame (store.push w) (v :: vars) ((v.name, scalarBinding store.size v.ty) :: env) :=
  .cons (frame.push w) fresh (fun _ mem => Nat.ne_of_lt (frame.allocated mem))
    Array.getElem?_push_size cell

/-- Leaving a nested scope drops the same leading local bindings on both sides. -/
theorem ScalarFrame.drop {store vars env} (frame : ScalarFrame store vars env) (n : Nat) :
    ScalarFrame store (vars.drop n) (env.drop n) := by
  induction frame generalizing n with
  | nil => simpa using ScalarFrame.nil (store := store)
  | cons tail fresh addr slot cell ih =>
    cases n with
    | zero => exact .cons tail fresh addr slot cell
    | succ k => exact ih k

end MojoGrimoire.Soundness
