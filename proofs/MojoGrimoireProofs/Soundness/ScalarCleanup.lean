import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
Returning from a scalar function destroys its owned locals and `var`
parameters, including conditionally initialized ones, skips its `read`
and `mut` parameters, whose cells keep complete values of their types, and
its references bound with `ref`, which it does not own, and changes no
other cell. Clearing a visited cell preserves the
fact that each remaining location contains a blank or a complete value
of a local, a scalar or a list of scalars.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- All bindings considered for cleanup are references bound with `ref`,
which the function does not own, or at a part of a cell: the root of a
cell that contains a blank or a complete value of a local when the
function owns it, and a part that holds a complete value of its type, a
scalar, a list of scalars or a struct of the program `prog`, when it does not. -/
def CleanupBindings (prog : Program) (store : Array Value) (env : Env) : Prop :=
  ∀ entry ∈ named env, entry.2.alias = true ∧ entry.2.owned = false ∨
    ∃ r owned t w, (∃ conv, entry.2 = ⟨r, owned, t, false, conv⟩) ∧ partAt store r = some w ∧
      (owned = true → r.path = [] ∧ (w = .uninit ∨ LocalValue t w)) ∧ (owned = false → ParamValue prog t w)

/-- Bindings in the same cell, neither a reference bound with `ref`, agree
on whether the function owns it. -/
def Owners (env : Env) : Prop :=
  ∀ a ∈ named env, ∀ b ∈ named env, a.2.alias = false → b.2.alias = false → a.2.ref.loc = b.2.ref.loc →
    a.2.owned = b.2.owned

/-- The binding of each variable of a frame: a reference's, or the binding
at a part of a cell of a variable that is no reference. -/
theorem ScalarFrameAt.entry {parts prog store vars env} (frame : ScalarFrameAt parts prog store vars env)
    {e : Name × Binding} (mem : e ∈ named env) : ∃ v ∈ vars, v.name = e.1 ∧
      ((∃ b, env.lookup v.name = some b ∧ RefBinding v b ∧ e.2 = b) ∨ ScalarAccess v.access ∧
        ∃ r w, (∃ conv, e.2 = partBinding r v conv) ∧ partAt store r = some w ∧
          (r.path = [] ∧ ScalarCell v w ∨ BorrowCell parts prog v w ∧ StructRoot store r)) := by
  obtain ⟨v, hv, name⟩ := List.mem_map.mp (frame.names.mem_iff.mpr (List.mem_map_of_mem mem))
  have bound : env.lookup v.name = some e.2 := name ▸ frame.found mem
  refine ⟨v, hv, name, ?_⟩
  by_cases access : ScalarAccess v.access
  · obtain ⟨r, w, ⟨_, found⟩, slot, cell⟩ := frame.lookupAny hv access
    rw [bound] at found
    exact .inr ⟨access, r, w, ⟨_, Option.some.inj found⟩, slot, cell⟩
  · obtain ⟨b, found, ref⟩ := frame.refBindings v hv access
    exact .inl ⟨b, found, ref, Option.some.inj (bound.symm.trans found)⟩

/-- Every scalar frame supplies the interpreter's cleanup precondition. -/
theorem ScalarFrameAt.cleanupBindings {parts prog store vars env} (frame : ScalarFrameAt parts prog store vars env) :
    CleanupBindings prog store env := by
  intro e mem
  obtain ⟨v, -, -, ⟨b, -, ⟨-, owned, alias⟩, rfl⟩ | ⟨access, r, w, ⟨_, found⟩, slot, cell⟩⟩ := frame.entry mem
  · exact .inl ⟨alias, owned⟩
  have notOwned (free : (v.access == .owned) = false) : v.access ≠ .owned := fun owned => by
    rw [owned] at free
    exact absurd free (by decide)
  rcases cell with ⟨root, cell⟩ | ⟨cell, -⟩
  · exact .inr ⟨r, v.access == .owned, v.ty, w, ⟨_, found⟩, slot, fun _ => ⟨root, cell.fits⟩,
      fun free => (cell.borrowed (notOwned free)).param prog⟩
  · refine .inr ⟨r, v.access == .owned, v.ty, w, ⟨_, found⟩, slot, fun owned => ?_, fun _ => .inl cell.whole⟩
    rw [access.free cell.free] at owned; cases owned

/-- A variable of a frame that is no reference is bound at the root of a
cell, or it borrows a part and owns no cell. -/
theorem ScalarFrameAt.rootOrBorrow {parts prog store vars env} (frame : ScalarFrameAt parts prog store vars env)
    {e : Name × Binding} (mem : e ∈ named env) (plain : e.2.alias = false) :
    ∃ v ∈ vars, v.name = e.1 ∧ e.2.owned = (v.access == .owned) ∧
      (e.2.ref.path = [] ∨ (v.access == .owned) = false) := by
  obtain ⟨v, hv, nv, ⟨c, -, ⟨-, -, alias⟩, eq⟩ | ⟨access, r, _, ⟨_, eq⟩, -, cell⟩⟩ := frame.entry mem
  · rw [eq, alias] at plain; cases plain
  refine ⟨v, hv, nv, by rw [eq]; rfl, ?_⟩
  rcases cell with ⟨root, -⟩ | ⟨cell, -⟩
  · exact .inl (by rw [eq]; exact root)
  · exact .inr (access.free cell.free)

/-- In a scalar frame two bindings in the same cell, neither a reference,
are the same or both borrows. An owner occupies the whole cell, so no
distinct borrow can share it. -/
theorem ScalarFrameAt.owners {parts prog store vars env} (frame : ScalarFrameAt parts prog store vars env) : Owners env := by
  intro a ha b hb pa pb same
  obtain ⟨v, hv, nv, ownA, ra⟩ := frame.rootOrBorrow ha pa
  obtain ⟨w, hw, nw, ownB, rb⟩ := frame.rootOrBorrow hb pb
  by_cases names : v.name = w.name
  · have la := frame.found ha
    have lb := frame.found hb
    rw [← nv, names, nw, lb] at la
    rw [Option.some.inj la]
  have seenA : env.lookup v.name = some a.2 := nv ▸ frame.found ha
  have seenB : env.lookup w.name = some b.2 := nw ▸ frame.found hb
  have both : (v.access == .owned) = false ∧ (w.access == .owned) = false := by
    have free (over : Overlaps a.2.ref b.2.ref) : (v.access == .owned) = false ∧ (w.access == .owned) = false := by
      obtain ⟨left, right⟩ := frame.apart v hv w hw names a.2 b.2 seenA seenB pa pb over
      rw [left, right]; exact ⟨rfl, rfl⟩
    rcases ra with root | readA
    · exact free ⟨same, .inl (by rw [root]; exact List.nil_prefix)⟩
    rcases rb with root | readB
    · exact free ⟨same, .inr (by rw [root]; exact List.nil_prefix)⟩
    exact ⟨readA, readB⟩
  rw [ownA, ownB, both.1, both.2]

/-- The cleanup precondition gives the parts of the cells of the
parameters the function does not own. -/
theorem CleanupBindings.borrowed {prog store env} (h : CleanupBindings prog store env) :
    Borrowed prog env store := by
  intro b mem plain free
  rcases h b mem with ⟨alias, -⟩ | ⟨r, owned, t, w, ⟨_, eq⟩, slot, -, full⟩
  · rw [plain] at alias; cases alias
  rw [eq] at free ⊢
  exact ⟨w, slot, full free⟩

/-- Clearing the root of an owned variable preserves compatibility of all
remaining bindings. -/
theorem CleanupBindings.clear {prog store env} (h : CleanupBindings prog store env) (owners : Owners env)
    {entry : Name × Binding} (mem : entry ∈ named env) (owned : entry.2.owned = true)
    (valid : entry.2.ref.loc < store.size) :
    CleanupBindings prog (store.set! entry.2.ref.loc .uninit) env := by
  have plain : entry.2.alias = false := by
    rcases h entry mem with ⟨-, free⟩ | ⟨r, own, t, w, ⟨_, binding⟩, rest⟩
    · rw [owned] at free; cases free
    · rw [binding]
  intro b hb
  obtain ref | ⟨r, bOwned, t, w, ⟨_, eq⟩, slot, typed, full⟩ := h b hb
  · exact .inl ref
  refine .inr ?_
  by_cases same : entry.2.ref.loc = r.loc
  · have agree := owners entry mem b hb plain (by rw [eq]) (by rw [same, eq])
    rw [owned, eq] at agree
    have root := (typed agree.symm).1
    rw [same] at valid ⊢
    obtain ⟨loc, path⟩ := r
    dsimp only at root
    subst root
    exact ⟨_, _, _, _, ⟨_, eq⟩, by rw [partAt_root]; exact Array.getElem?_setIfInBounds_self_of_lt valid,
      fun _ => ⟨rfl, .inl rfl⟩, fun free => absurd (agree.trans free) (by decide)⟩
  · refine ⟨_, _, _, _, ⟨_, eq⟩, ?_, typed, full⟩
    have keep : (store.set! entry.2.ref.loc .uninit)[r.loc]? = store[r.loc]? :=
      Array.getElem?_setIfInBounds_ne same
    simpa only [partAt, keep] using slot

/-- The blank of either complete scalar is the uninitialized slot. -/
theorem ScalarValue.blank {t v} (h : ScalarValue t v) : v.blank = .uninit := by cases h <;> rfl

/-- A cleanup step skips a blank or clears the cell before destroying its
complete value. Both leave the remaining scalar slots compatible. -/
theorem cleanupRoot {prog : Program} {fuel : Nat} {m : Machine} {env : Env}
    (bindings : CleanupBindings prog m.store env) (owners : Owners env) {entry : Name × Binding}
    (mem : entry ∈ named env) :
    Executes (do if entry.2.owned then destroyRef entry.2.ref (destroy prog fuel) (ifPresent := true))
      m (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) := by
  obtain ⟨alias, free⟩ | ⟨⟨loc, path⟩, owned, t, w, ⟨_, binding⟩, slot, typed, -⟩ := bindings entry mem
  · simp only [free, Bool.false_eq_true, ite_false]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  have named : ∃ b ∈ named env, b.2.ref.loc = loc := ⟨entry, mem, by simp [binding]⟩
  cases owned with
  | false =>
    simp only [binding, Bool.false_eq_true, ite_false]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  | true =>
  obtain ⟨root, held⟩ := typed rfl
  dsimp only at root
  subst root
  rw [partAt_root] at slot
  simp only [binding, ite_true, destroyRef]
  apply (inspectRoot slot).bindExec
  by_cases empty : w.empty = true
  · simp only [empty, Bool.true_or, Bool.and_self, ite_true]
    exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
  · have scalar : LocalValue t w := held.resolve_left (by rintro rfl; exact empty rfl)
    simp only [Bool.true_or, Bool.true_and, empty, scalar.blank]
    refine Executes.unlessKept (fun
      | .inl ⟨_, _, eq⟩ => by subst eq; cases scalar with | scalar typed => cases typed
      | .inr ⟨inner, _⟩ => absurd rfl inner) ?_
    apply (writeRoot slot .uninit).bind
    intro _ state stored
    have valid : entry.2.ref.loc < m.store.size := by
      rw [binding]
      exact (getElem?_eq_some_iff.mp slot).choose
    have cleared := bindings.clear owners mem (by rw [binding]) valid
    rw [binding] at cleared
    exact (destroyLocal scalar prog fuel state).executes.weaken fun _ _ h =>
      h.2 ▸ stored ▸ ⟨cleared, Confined.set .uninit named fun s fs eq => by
        rw [slot] at eq
        cases Option.some.inj eq
        cases scalar with
        | scalar typed => cases typed⟩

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
    refine Executes.bind (q := fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) ?_ ?_
    · by_cases inside : e ∈ named env
      · exact cleanupRoot bindings owners inside
      · simp only [owned_of_unnamed (included e (.head _)) inside, Bool.false_eq_true, ite_false]
        exact Executes.pure ⟨bindings, Confined.refl env m.store⟩
    intro _ state h
    apply (ih (fun b mem => included b (.tail _ mem)) state h.1).weaken
    exact fun _ _ next => ⟨next.1, h.2.trans next.2⟩

/-- The actual function-exit cleanup of locals that each hold a blank or a
complete scalar is safe at every fuel and stack depth, changes only the
cells of those locals, and leaves a complete value of its type in the cell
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
leaves a complete value of its type in the cell of each parameter the
function does not own. -/
theorem destroyOwnedScalar {parts prog vars env m} (frame : ScalarFrameAt parts prog m.store vars env)
    (fuel : Nat) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) :=
  destroyOwnedBindings frame.cleanupBindings frame.owners fuel

end MojoGrimoire.Soundness
