import MojoGrimoire.Soundness.ScalarLocals

/-!
Returning from a scalar function destroys its owned locals and `var`
parameters, including conditionally initialized ones, skips its `read`
and `mut` parameters, whose cells keep their scalars, and changes no
other cell. Clearing a visited cell preserves the
fact that each remaining location contains a blank or a complete value
of a local, a scalar or a list of scalars.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- All bindings considered for cleanup are at the root of a cell that
contains a blank or a complete value of a local, and a scalar when the function
does not own it. -/
def CleanupBindings (store : Array Value) (env : Env) : Prop :=
  ∀ entry ∈ env, ∃ loc owned t w, entry.2 = ⟨⟨loc, []⟩, owned, t, false⟩ ∧ store[loc]? = some w ∧
    (w = .uninit ∨ LocalValue t w) ∧ (owned = false → ScalarValue t w)

/-- Bindings in the same cell agree on whether the function owns it. -/
def Owners (env : Env) : Prop :=
  ∀ a ∈ env, ∀ b ∈ env, a.2.ref.loc = b.2.ref.loc → a.2.owned = b.2.owned

/-- Every scalar frame supplies the interpreter's cleanup precondition. -/
theorem ScalarFrame.cleanupBindings {store vars env} (frame : ScalarFrame store vars env) :
    CleanupBindings store env := by
  intro e mem
  obtain ⟨v, hv, name⟩ := List.mem_map.mp (frame.names.mem_iff.mpr (List.mem_map_of_mem mem))
  obtain ⟨loc, w, found, slot, cell⟩ := frame.lookup hv
  rw [name, lookup_of_mem frame.envDistinct mem] at found
  refine ⟨loc, v.access == .owned, v.ty, w, Option.some.inj found, slot, cell.fits,
    fun free => cell.borrowed fun owned => ?_⟩
  rw [owned] at free
  exact absurd free (by decide)

/-- In a scalar frame each cell belongs to one variable. -/
theorem ScalarFrame.owners {store vars env} (frame : ScalarFrame store vars env) : Owners env :=
  fun _ ha _ hb loc => by rw [frame.same_of_loc ha hb loc]

/-- The cleanup precondition gives the cells of the parameters the
function does not own. -/
theorem CleanupBindings.borrowed {store env} (h : CleanupBindings store env) : Borrowed env store := by
  intro b mem free
  obtain ⟨loc, owned, t, w, eq, slot, -, full⟩ := h b mem
  rw [eq] at free ⊢
  exact ⟨w, slot, full free⟩

/-- Clearing the root of an owned variable preserves compatibility of all
remaining bindings. -/
theorem CleanupBindings.clear {store env} (h : CleanupBindings store env) (owners : Owners env)
    {entry : Name × Binding} (mem : entry ∈ env) (owned : entry.2.owned = true)
    (valid : entry.2.ref.loc < store.size) :
    CleanupBindings (store.set! entry.2.ref.loc .uninit) env := by
  intro b hb
  obtain ⟨here, bOwned, t, w, eq, slot, typed, full⟩ := h b hb
  by_cases same : entry.2.ref.loc = here
  · have agree := owners entry mem b hb (by rw [same, eq])
    rw [owned, eq] at agree
    rw [same] at valid ⊢
    exact ⟨_, _, _, _, eq, Array.getElem?_setIfInBounds_self_of_lt valid, .inl rfl,
      fun free => absurd (agree.trans free) (by decide)⟩
  · exact ⟨_, _, _, _, eq, (Array.getElem?_setIfInBounds_ne same).trans slot, typed, full⟩

/-- The blank of either complete scalar is the uninitialized slot. -/
theorem ScalarValue.blank {t v} (h : ScalarValue t v) : v.blank = .uninit := by cases h <;> rfl

/-- A cleanup step skips a blank or clears the cell before destroying its
complete value. Both leave the remaining scalar slots compatible. -/
theorem cleanupRoot {prog : Program} {fuel : Nat} {m : Machine} {env : Env}
    (bindings : CleanupBindings m.store env) (owners : Owners env) {entry : Name × Binding}
    (mem : entry ∈ env) :
    Executes (do if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) := by
  obtain ⟨loc, owned, t, w, binding, slot, typed, -⟩ := bindings entry mem
  have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨entry, mem, by simp [binding]⟩
  cases owned with
  | false =>
    simp only [binding, Bool.false_eq_true, ite_false]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  | true =>
  simp only [binding, ite_true, destroyRef]
  apply (inspectRoot slot).bindExec
  by_cases empty : w.empty = true
  · simp only [empty, Bool.and_self, ite_true]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  · have scalar : LocalValue t w := typed.resolve_left (by rintro rfl; exact empty rfl)
    simp only [Bool.true_and, empty, scalar.blank]
    apply (writeRoot slot .uninit).bind
    intro _ state stored
    have valid : entry.2.ref.loc < m.store.size := by
      rw [binding]
      exact (getElem?_eq_some_iff.mp slot).choose
    have cleared := bindings.clear owners mem (by rw [binding]) valid
    rw [binding] at cleared
    exact (destroyLocal scalar prog fuel state).executes.weaken fun _ _ h =>
      h.2 ▸ stored ▸ ⟨cleared, Confined.set .uninit named⟩

/-- Visiting the chosen scalar locals in order can stop early, for lack
of fuel or stack or at an index out of bounds, or finish cleanup. The input list may be the environment in reverse order. -/
theorem cleanupEach (prog : Program) (fuel : Nat) (env : Env) (entries : Env)
    (included : ∀ b ∈ entries, b ∈ env) (owners : Owners env) (m : Machine)
    (bindings : CleanupBindings m.store env) :
    Executes (entries.forM fun entry => do
      if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) := by
  induction entries generalizing m with
  | nil => exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  | cons e rest ih =>
    rw [List.forM]
    apply (cleanupRoot bindings owners (included e (.head _))).bind
    intro _ state h
    apply (ih (fun b mem => included b (.tail _ mem)) state h.1).weaken
    exact fun _ _ next => ⟨next.1, h.2.trans next.2⟩

/-- The actual function-exit cleanup of locals that each hold a blank or a
complete scalar is safe at every fuel and stack depth, changes only the
cells of those locals, and leaves a scalar of its type in the cell of
each parameter the function does not own. -/
theorem destroyOwnedBindings {env m} (bindings : CleanupBindings m.store env) (owners : Owners env)
    (prog : Program) (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    exact (cleanupEach prog n env env.reverse (fun _ mem => List.mem_reverse.mp mem) owners m
      bindings).nested 1

/-- The actual function-exit cleanup of an arbitrary scalar frame is safe
at every fuel and stack depth, changes only the cells of its locals, and
leaves a scalar of its type in the cell of each parameter the function
does not own. -/
theorem destroyOwnedScalar {vars env m} (frame : ScalarFrame m.store vars env)
    (prog : Program) (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) :=
  destroyOwnedBindings frame.cleanupBindings frame.owners prog fuel

end MojoGrimoire.Soundness
