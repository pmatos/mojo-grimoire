import MojoGrimoire.Soundness.ScalarLocals

/-!
Returning from a scalar function destroys its owned locals and `var`
parameters, including conditionally initialized ones, skips its `read`
and `mut` parameters, whose cells keep whole values of their types, and
its references bound with `ref`, which it does not own, and changes no
other cell. Clearing a visited cell preserves the
fact that each remaining location contains a blank or a complete value
of a local, a scalar or a list of scalars.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- All bindings considered for cleanup are references bound with `ref`,
which the function does not own, or at the root of a cell that contains a
blank or a complete value of a local when the function owns it, and a
whole value of its type, a scalar or a struct of the program `prog`, when
it does not. -/
def CleanupBindings (prog : Program) (store : Array Value) (env : Env) : Prop :=
  ∀ entry ∈ env, entry.2.alias = true ∧ entry.2.owned = false ∨
    ∃ loc owned t w, entry.2 = ⟨⟨loc, []⟩, owned, t, false⟩ ∧ store[loc]? = some w ∧
      (owned = true → w = .uninit ∨ LocalValue t w) ∧ (owned = false → WholeValue prog t w)

/-- Bindings in the same cell, neither a reference bound with `ref`, agree
on whether the function owns it. -/
def Owners (env : Env) : Prop :=
  ∀ a ∈ env, ∀ b ∈ env, a.2.alias = false → b.2.alias = false → a.2.ref.loc = b.2.ref.loc →
    a.2.owned = b.2.owned

/-- The binding of each variable of a frame: a reference's, or the binding
at the root of the cell of a variable that is no reference. -/
theorem ScalarFrame.entry {prog store vars env} (frame : ScalarFrame prog store vars env)
    {e : Name × Binding} (mem : e ∈ env) : ∃ v ∈ vars, v.name = e.1 ∧
      ((∃ b, env.lookup v.name = some b ∧ RefBinding v b ∧ e.2 = b) ∨ ScalarAccess v.access ∧
        ∃ loc w, e.2 = varBinding loc v ∧ store[loc]? = some w ∧ (ScalarCell v w ∨ StructCell prog v w)) := by
  obtain ⟨v, hv, name⟩ := List.mem_map.mp (frame.names.mem_iff.mpr (List.mem_map_of_mem mem))
  have bound : env.lookup v.name = some e.2 := name ▸ lookup_of_mem frame.envDistinct mem
  refine ⟨v, hv, name, ?_⟩
  by_cases access : ScalarAccess v.access
  · obtain ⟨loc, w, found, slot, cell⟩ := frame.lookupAny hv access
    rw [bound] at found
    exact .inr ⟨access, loc, w, Option.some.inj found, slot, cell⟩
  · obtain ⟨b, found, ref⟩ := frame.refBindings v hv access
    exact .inl ⟨b, found, ref, Option.some.inj (bound.symm.trans found)⟩

/-- Every scalar frame supplies the interpreter's cleanup precondition. -/
theorem ScalarFrame.cleanupBindings {prog store vars env} (frame : ScalarFrame prog store vars env) :
    CleanupBindings prog store env := by
  intro e mem
  obtain ⟨v, -, -, ⟨b, -, ⟨-, owned, alias⟩, rfl⟩ | ⟨-, loc, w, found, slot, cell⟩⟩ := frame.entry mem
  · exact .inl ⟨alias, owned⟩
  have notOwned (free : (v.access == .owned) = false) : v.access ≠ .owned := fun owned => by
    rw [owned] at free
    exact absurd free (by decide)
  rcases cell with cell | cell
  · exact .inr ⟨loc, v.access == .owned, v.ty, w, found, slot, fun _ => cell.fits,
      fun free => .scalar (cell.borrowed (notOwned free))⟩
  · refine .inr ⟨loc, v.access == .owned, v.ty, w, found, slot, fun owned => ?_, fun _ => cell.whole⟩
    rw [cell.access] at owned
    exact absurd owned (by decide)

/-- In a scalar frame two bindings in the same cell, neither a reference,
are the same or both `read` parameters, which the function does not own. -/
theorem ScalarFrame.owners {prog store vars env} (frame : ScalarFrame prog store vars env) : Owners env := by
  intro a ha b hb pa pb same
  obtain ⟨v, hv, nv, ⟨c, -, ⟨-, -, alias⟩, eq⟩ | ⟨-, la, -, ea, -⟩⟩ := frame.entry ha
  · rw [eq, alias] at pa; cases pa
  obtain ⟨w, hw, nw, ⟨c, -, ⟨-, -, alias⟩, eq⟩ | ⟨-, lb, -, eb, -⟩⟩ := frame.entry hb
  · rw [eq, alias] at pb; cases pb
  by_cases names : v.name = w.name
  · have la := lookup_of_mem frame.envDistinct ha
    have lb := lookup_of_mem frame.envDistinct hb
    rw [← nv, names, nw, lb] at la
    rw [Option.some.inj la]
  · have seenA : env.lookup v.name = some a.2 := nv ▸ lookup_of_mem frame.envDistinct ha
    have seenB : env.lookup w.name = some b.2 := nw ▸ lookup_of_mem frame.envDistinct hb
    obtain ⟨ra, rb⟩ := frame.apart v hv w hw names a.2 b.2 seenA seenB pa pb
      (Overlaps.root (by rw [ea]; rfl) (by rw [eb]; rfl) same)
    rw [ea, eb]
    simp [varBinding, ra, rb]

/-- The cleanup precondition gives the cells of the parameters the
function does not own. -/
theorem CleanupBindings.borrowed {prog store env} (h : CleanupBindings prog store env) :
    Borrowed prog env store := by
  intro b mem plain free
  rcases h b mem with ⟨alias, -⟩ | ⟨loc, owned, t, w, eq, slot, -, full⟩
  · rw [plain] at alias; cases alias
  rw [eq] at free ⊢
  exact ⟨w, slot, full free⟩

/-- Clearing the root of an owned variable preserves compatibility of all
remaining bindings. -/
theorem CleanupBindings.clear {prog store env} (h : CleanupBindings prog store env) (owners : Owners env)
    {entry : Name × Binding} (mem : entry ∈ env) (owned : entry.2.owned = true)
    (valid : entry.2.ref.loc < store.size) :
    CleanupBindings prog (store.set! entry.2.ref.loc .uninit) env := by
  have plain : entry.2.alias = false := by
    rcases h entry mem with ⟨-, free⟩ | ⟨loc, own, t, w, binding, rest⟩
    · rw [owned] at free; cases free
    · rw [binding]
  intro b hb
  obtain ref | ⟨here, bOwned, t, w, eq, slot, typed, full⟩ := h b hb
  · exact .inl ref
  refine .inr ?_
  by_cases same : entry.2.ref.loc = here
  · have agree := owners entry mem b hb plain (by rw [eq]) (by rw [same, eq])
    rw [owned, eq] at agree
    rw [same] at valid ⊢
    exact ⟨_, _, _, _, eq, Array.getElem?_setIfInBounds_self_of_lt valid, fun _ => .inl rfl,
      fun free => absurd (agree.trans free) (by decide)⟩
  · exact ⟨_, _, _, _, eq, (Array.getElem?_setIfInBounds_ne same).trans slot, typed, full⟩

/-- The blank of either complete scalar is the uninitialized slot. -/
theorem ScalarValue.blank {t v} (h : ScalarValue t v) : v.blank = .uninit := by cases h <;> rfl

/-- A cleanup step skips a blank or clears the cell before destroying its
complete value. Both leave the remaining scalar slots compatible. -/
theorem cleanupRoot {prog : Program} {fuel : Nat} {m : Machine} {env : Env}
    (bindings : CleanupBindings prog m.store env) (owners : Owners env) {entry : Name × Binding}
    (mem : entry ∈ env) :
    Executes (do if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) := by
  obtain ⟨alias, free⟩ | ⟨loc, owned, t, w, binding, slot, typed, -⟩ := bindings entry mem
  · simp only [free, Bool.false_eq_true, ite_false]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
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
  · have scalar : LocalValue t w := (typed rfl).resolve_left (by rintro rfl; exact empty rfl)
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
    (bindings : CleanupBindings prog m.store env) :
    Executes (entries.forM fun entry => do
      if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) := by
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
cells of those locals, and leaves a whole value of its type in the cell
of each parameter the function does not own. -/
theorem destroyOwnedBindings {prog : Program} {env m} (bindings : CleanupBindings prog m.store env) (owners : Owners env)
    (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    exact (cleanupEach prog n env env.reverse (fun _ mem => List.mem_reverse.mp mem) owners m
      bindings).nested 1

/-- The actual function-exit cleanup of an arbitrary scalar frame is safe
at every fuel and stack depth, changes only the cells of its locals, and
leaves a whole value of its type in the cell of each parameter the
function does not own. -/
theorem destroyOwnedScalar {prog vars env m} (frame : ScalarFrame prog m.store vars env)
    (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) :=
  destroyOwnedBindings frame.cleanupBindings frame.owners fuel

end MojoGrimoire.Soundness
