import MojoGrimoire.Soundness.ScalarLocals

/-!
Returning from a scalar function destroys its owned locals and `var`
parameters, including conditionally initialized ones, skips its `read`
parameters, and changes no other cell. Clearing a visited cell preserves the
fact that each remaining location contains a blank or a complete scalar.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- All bindings considered for cleanup are at the root of a cell that
contains a blank or a complete scalar. -/
def CleanupBindings (store : Array Value) (env : Env) : Prop :=
  ∀ entry ∈ env, ∃ loc owned t w, entry.2 = ⟨⟨loc, []⟩, owned, t, false⟩ ∧ store[loc]? = some w ∧
    (w = .uninit ∨ ScalarValue t w)

/-- Every scalar frame supplies the interpreter's cleanup precondition. -/
theorem ScalarFrame.cleanupBindings {store vars env} (frame : ScalarFrame store vars env) :
    CleanupBindings store env := by
  intro e mem
  obtain ⟨v, hv, name⟩ := List.mem_map.mp (frame.names.mem_iff.mpr (List.mem_map_of_mem mem))
  obtain ⟨loc, w, found, slot, cell⟩ := frame.lookup hv
  rw [name, lookup_of_mem frame.envDistinct mem] at found
  exact ⟨loc, _, _, w, Option.some.inj found, slot, cell.fits⟩

/-- Clearing any allocated root preserves compatibility of all remaining bindings. -/
theorem CleanupBindings.clear {store env} (h : CleanupBindings store env) {loc}
    (valid : loc < store.size) : CleanupBindings (store.set! loc .uninit) env := by
  intro b mem
  obtain ⟨here, owned, t, w, eq, slot, typed⟩ := h b mem
  by_cases same : loc = here
  · subst here
    exact ⟨_, _, _, _, eq, Array.getElem?_setIfInBounds_self_of_lt valid, .inl rfl⟩
  · exact ⟨_, _, _, _, eq, (Array.getElem?_setIfInBounds_ne same).trans slot, typed⟩

/-- The blank of either complete scalar is the uninitialized slot. -/
theorem ScalarValue.blank {t v} (h : ScalarValue t v) : v.blank = .uninit := by cases h <;> rfl

/-- A cleanup step skips a blank or clears the cell before destroying its
complete value. Both leave the remaining scalar slots compatible. -/
theorem cleanupRoot {prog : Program} {fuel : Nat} {m : Machine} {env : Env}
    (bindings : CleanupBindings m.store env) {entry : Name × Binding} (mem : entry ∈ env) :
    Executes (do if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) := by
  obtain ⟨loc, owned, t, w, binding, slot, typed⟩ := bindings entry mem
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
  · have scalar : ScalarValue t w := typed.resolve_left (by rintro rfl; exact empty rfl)
    simp only [Bool.true_and, empty, scalar.blank]
    apply (writeRoot slot .uninit).bind
    intro _ state stored
    exact (destroyScalar scalar prog fuel state).executes.weaken fun _ _ h =>
      h.2 ▸ stored ▸ ⟨bindings.clear (getElem?_eq_some_iff.mp slot).choose, Confined.set .uninit named⟩

/-- Visiting the chosen scalar locals in order can exhaust the budget
or finish cleanup. The input list may be the environment in reverse order. -/
theorem cleanupEach (prog : Program) (fuel : Nat) (env : Env) (entries : Env)
    (included : ∀ b ∈ entries, b ∈ env) (m : Machine) (bindings : CleanupBindings m.store env) :
    Executes (entries.forM fun entry => do
      if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings store env ∧ Confined env env m.store store) := by
  induction entries generalizing m with
  | nil => exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  | cons e rest ih =>
    rw [List.forM]
    apply (cleanupRoot bindings (included e (.head _))).bind
    intro _ state h
    apply (ih (fun b mem => included b (.tail _ mem)) state h.1).weaken
    exact fun _ _ next => ⟨next.1, h.2.trans next.2⟩

/-- The actual function-exit cleanup of locals that each hold a blank or a
complete scalar is safe at every fuel and stack depth, and changes only
the cells of those locals. -/
theorem destroyOwnedBindings {env m} (bindings : CleanupBindings m.store env)
    (prog : Program) (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m (fun _ store => Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    exact ((cleanupEach prog n env env.reverse (fun _ mem => List.mem_reverse.mp mem) m
      bindings).weaken (fun _ _ done => done.2)).nested 1

/-- The actual function-exit cleanup of an arbitrary scalar frame is safe
at every fuel and stack depth, and changes only the cells of its locals. -/
theorem destroyOwnedScalar {vars env m} (frame : ScalarFrame m.store vars env)
    (prog : Program) (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m (fun _ store => Confined env env m.store store) :=
  destroyOwnedBindings frame.cleanupBindings prog fuel

end MojoGrimoire.Soundness
