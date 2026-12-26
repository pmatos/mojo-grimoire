import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.ValuePart

/-!
Destroying places of the store: whole cells, and fields of a cell, as the
destructor of a struct destroys the fields of `self` one by one. A place is
due when it holds a value that can be destroyed safely, or holds nothing
and its destruction is conditional. Destroying a due place leaves nothing
in it and changes no part of the store apart from it. The same holds of
each way in which several places are destroyed in order: by an operation
(`dropAll`), by the drop statements at the start of a block, and by a
function that returns (`destroyOwned`). Reading a place that holds nothing,
or destroying it unconditionally once there is fuel to do so, is stuck.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Two references name places that share no part: they are in different
cells, or their paths part ways. -/
def RefApart (a b : Ref) : Prop := a.loc ≠ b.loc ∨ Diverge a.path b.path

theorem RefApart.symm {a b : Ref} (h : RefApart a b) : RefApart b a := h.imp Ne.symm Diverge.symm

/-- The store `new` has every cell of `old`, and each part of `old` that is
apart from all the places `rs` is the same in both. -/
structure Spares (rs : List Ref) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  parts : ∀ q w, partAt old q = some w → (∀ r ∈ rs, RefApart r q) → partAt new q = some w

namespace Spares

theorem refl (rs : List Ref) (store : Array Value) : Spares rs store store :=
  ⟨Nat.le_refl _, fun _ _ h _ => h⟩

theorem trans {rs rs' : List Ref} {a b c : Array Value} (first : Spares rs a b) (second : Spares rs' b c) :
    Spares (rs ++ rs') a c :=
  ⟨Nat.le_trans first.size second.size, fun q w h away => second.parts q w
    (first.parts q w h fun r mem => away r (List.mem_append_left _ mem))
    fun r mem => away r (List.mem_append_right _ mem)⟩

/-- Sparing nothing but the places `rs` spares what is outside places that include them. -/
theorem mono {rs rs' : List Ref} {old new : Array Value} (h : Spares rs old new) (sub : rs ⊆ rs') :
    Spares rs' old new :=
  ⟨h.size, fun q w part away => h.parts q w part fun r mem => away r (sub mem)⟩

/-- Every cell of the old store is the same when no place is given up. -/
theorem cells {old new : Array Value} (h : Spares [] old new) {i : Nat} (lt : i < old.size) :
    new[i]? = old[i]? := by
  have part := h.parts ⟨i, []⟩ old[i] (by simp [partAt, lt, Value.part]) (by simp)
  simp only [partAt, Option.bind_eq_some_iff, Value.part, Option.some.injEq] at part
  obtain ⟨w, slot, rfl⟩ := part
  simp [slot, lt]

/-- A change that gives up no place is the frame of a call that changes no
variable of its caller. -/
theorem overwrites {old new : Array Value} (h : Spares [] old new) (env : Env) : Overwrites env old new :=
  ⟨h.size, fun _ lt => .inl (h.cells lt)⟩

/-- Allocating a cell changes no part. -/
theorem push (store : Array Value) (w : Value) : Spares [] store (store.push w) := by
  refine ⟨by simp, fun q u h _ => ?_⟩
  simp only [partAt, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, slot, part⟩ := h
  have lt := (getElem?_eq_some_iff.mp slot).choose
  exact ⟨v, by simpa [Array.getElem?_push, Nat.ne_of_lt lt] using slot, part⟩

end Spares

/-- Writing a part that the path of a reference leads to replaces it in
its cell. -/
theorem writeRun {m : Machine} {r : Ref} {v v' w : Value} (slot : m.store[r.loc]? = some v)
    (set : v.put r.path w = some v') (writable : Writable m) :
    (writeRef r w).run m = (.ok (), {m with store := m.store.set! r.loc v'}) := by
  unfold writeRef
  rw [runStepBind, runStepGet]
  simp only [show m.book.readOnly = [] from writable.1, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [runStepBind, runStepGet]
  simp only [slot, Value.put_set set]
  exact noteAccess_after (by exact congrArg Threads.races writable.2)

/-- A part that cannot be replaced along a path of fields is none that the
interpreter replaces. -/
theorem replace_fields {through : Value → Window → List Step → Value → Option Value} {w : Value} :
    ∀ {p : List Step} {v : Value}, FieldsOnly p → v.put p w = none → v.replace through p w = none
  | [], _, _, h => by cases h
  | step :: p, v, only, h => by
    obtain ⟨f, rfl⟩ := only step (.head _)
    cases v with
    | struct s fs =>
      cases found : fs.lookup f with
      | none => simp [Value.replace, found]
      | some old =>
        cases new : old.put p w with
        | none => simp [Value.replace, found, replace_fields only.tail new]
        | some _ => simp [Value.put, found, new] at h
    | _ => rfl

/-- Writing a part that the path of a reference does not lead to is stuck. -/
theorem writeStuck {m : Machine} {r : Ref} {v w : Value} (only : FieldsOnly r.path) (slot : m.store[r.loc]? = some v)
    (set : v.put r.path w = none) (writable : Writable m) :
    (writeRef r w).run m = (.error (.error (.stuck "no such part")), m) := by
  unfold writeRef
  rw [runStepBind, runStepGet]
  simp only [show m.book.readOnly = [] from writable.1, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [runStepBind, runStepGet]
  simp only [slot, show v.set r.path w = none from replace_fields only set, missingPart]
  split
  · next eq =>
    obtain ⟨f, step⟩ := only _ (List.mem_of_getLast? eq)
    cases step
  · simp only [Bool.false_eq_true, ite_false]
    split
    · next elem =>
      obtain ⟨s, mem, elem⟩ := List.any_eq_true.mp elem
      obtain ⟨f, rfl⟩ := only s mem
      cases elem
    · rfl

/-- Writing over a part that holds something puts the new value there, and
changes no part apart from it. -/
theorem writePart {m : Machine} {r : Ref} {u : Value} (part : partAt m.store r = some u)
    (only : FieldsOnly r.path) (present : u ≠ .uninit) (w : Value) :
    Executes (writeRef r w) m (fun _ store => partAt store r = some w ∧ Spares [r] m.store store) := by
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨v', set⟩ := set_of_get w r.path only get present
  have lt := (getElem?_eq_some_iff.mp slot).choose
  suffices written : partAt (m.store.set! r.loc v') r = some w ∧ Spares [r] m.store (m.store.set! r.loc v') by
    intro depth writable
    rw [runLift, writeRun (m := {m with depth, deferred := []}) slot set writable]
    exact ⟨⟨rfl, rfl, writable⟩, written⟩
  refine ⟨?_, by simp, fun q x old away => ?_⟩
  · simp [partAt, lt, get_set w r.path only set]
  · obtain ⟨c, cell, inner⟩ := Option.bind_eq_some_iff.mp old
    by_cases same : r.loc = q.loc
    · have paths := (away r (.head _)).resolve_left (fun ne => ne same)
      rw [← same, slot] at cell
      cases cell
      simp [partAt, ← same, lt, get_set_apart w r.path q.path only paths set, inner]
    · simp [partAt, Array.getElem?_setIfInBounds_ne same, cell, inner]

/-- The value `v` holds something, and destroying it with `destroy` is safe
from any state and changes no part of the store. -/
def Destroys (destroy : Value → EvalM Unit) (v : Value) : Prop :=
  v.empty = false ∧ ∀ s : Machine, Executes (destroy v) s (fun _ store => Spares [] s.store store)

/-- The places `rs` have ended in the store `new`: each holds nothing, or a
struct whose end runs nothing, which stays in memory with addresses
(`keepsBytes`). The store spares every part of `old` apart from them. -/
structure Cleared (rs : List Ref) (old new : Array Value) : Prop where
  empty : ∀ r ∈ rs, ∃ w, partAt new r = some w ∧ (w.empty = true ∨ ∃ s fs, w = .struct s fs)
  spares : Spares rs old new

/-- The place `r`, reached through fields alone, may be destroyed: it holds a value that `destroy`
destroys, or it holds nothing and the destruction is conditional. -/
def Due (destroy : Value → EvalM Unit) (store : Array Value) (r : Ref) (ifPresent : Bool) : Prop :=
  FieldsOnly r.path ∧ ∃ w, partAt store r = some w ∧ (Destroys destroy w ∨ ifPresent = true ∧ w.empty = true)

/-- What is due in a store is due in any store that spares it. -/
theorem Due.spared {destroy : Value → EvalM Unit} {old new : Array Value} {r : Ref} {ifPresent : Bool}
    {rs : List Ref} (due : Due destroy old r ifPresent) (spares : Spares rs old new)
    (away : ∀ q ∈ rs, RefApart q r) : Due destroy new r ifPresent :=
  let ⟨only, w, part, ok⟩ := due
  ⟨only, w, spares.parts r w part away, ok⟩

/-- Destroying a place that may be destroyed leaves nothing in it and
changes no part apart from it. -/
theorem destroyDue {destroy : Value → EvalM Unit} {m : Machine} {r : Ref} {ifPresent : Bool}
    (due : Due destroy m.store r ifPresent) :
    Executes (destroyRef r destroy ifPresent) m (fun _ store => Cleared [r] m.store store) := by
  obtain ⟨only, w, part, ok⟩ := due
  unfold destroyRef
  refine ReadOnly.bindExec (.ofStep fun depth => inspectRun (m := {m with depth, deferred := []}) part) ?_
  rcases ok with ⟨present, safe⟩ | ⟨rfl, empty⟩
  · simp only [present, Bool.and_false, Bool.false_eq_true, ite_false]
    refine Executes.unlessKept (fun kept => ⟨by simpa using ⟨w, part, .inr kept⟩, Spares.refl _ _⟩) ?_
    refine (writePart part only (by rintro rfl; cases present) w.blank).bind fun _ s ⟨now, spares⟩ => ?_
    refine (safe s).weaken fun _ store kept => ⟨?_, (spares.trans kept)⟩
    simpa using ⟨w.blank, kept.parts r _ now (by simp), .inl (blank_empty w)⟩
  · simp only [empty]
    exact Executes.pure ⟨by simpa using ⟨w, part, .inl empty⟩, Spares.refl _ _⟩

/-- A path of fields leads through no bytes. -/
theorem fields_throughBytes {r : Ref} (only : FieldsOnly r.path) : r.throughBytes = false := by
  unfold Ref.throughBytes
  rw [List.any_eq_false]
  intro s mem
  obtain ⟨f, rfl⟩ := only s mem
  simp

/-- A strict destruction of a place that holds nothing, outside of memory with addresses,
is stuck once there is fuel for it, so a run that is never stuck makes none. An
element a list left without a value (`Value.settled`) is no such place. -/
theorem destroyed_once {prog : Program} {fuel : Nat} {m : Machine} {r : Ref} {w : Value} (writable : Writable m)
    (unnoted : m.book.arrays[r.loc]? = none)
    (only : FieldsOnly r.path) (part : partAt m.store r = some w) (empty : w.empty = true)
    (unsettled : w.settled = false) :
    ∃ what, ((destroyRef r (destroy prog (fuel + 1))).solo m).1 = .error (.error (.stuck what)) := by
  unfold destroyRef
  rw [runReadBind, runLift, inspectRun part]
  simp only [fields_throughBytes only, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false]
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  rw [runReadBind, runLift, keepsBytes_unnoted unnoted]
  simp only [Bool.false_eq_true, ite_false]
  rw [runReadBind, runLift]
  cases set : v.put r.path w.blank with
  | none => exact ⟨_, by rw [writeStuck only slot set writable]⟩
  | some v' =>
    refine ⟨"destroying an uninitialized value", ?_⟩
    rw [writeRun slot set writable]
    simp only [destroy, empty, unsettled, Bool.not_false, Bool.and_self, ite_true]
    rfl

/-- A read of such a place is stuck where the program has one thread and no address of the
location, so a run that is never stuck reads none that a destruction emptied. -/
theorem read_destroyed {m : Machine} {r : Ref} {w : Value} (only : FieldsOnly r.path)
    (unplaced : m.book.places[r.loc]? = none) (unnoted : m.book.arrays[r.loc]? = none)
    (unbuffered : m.book.entries.find? (fun e => e.buffer && e.home.loc == r.loc) = none)
    (part : partAt m.store r = some w) (empty : w.empty = true)
    (unsettled : w.settled = false) (alone : m.threads.races = none) (elements : Bool) :
    ((readRef r elements).run m).1 =
      .error (.error (.stuck "reading an uninitialized or destroyed value")) := by
  have unread := empty_unreadable w empty
  have gone : (goneAt r).run m = (.ok (), m) := by
    unfold goneAt inMemory
    simp only [bind_assoc, pure_bind]
    rw [runStepBind, runStepGet]
    simp only [unplaced, Option.bind_none, unbuffered, show ((none : Option AddressEntry) <|> none) = none from rfl]
    rw [runStepBind, runStepGet]
    simp only [unnoted, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  have fails : (readValue w).run m = (.error (.error (.stuck "reading an uninitialized or destroyed value")), m) := by
    simp only [readValue, unread, unsettled, Bool.false_eq_true]
    rfl
  have noted {header : Bool} : (noteAccess r .read header).run m = (.ok (), m) := noteAccess_alone alone r .read header
  unfold readRef
  rw [runStepBind, inspectRun part]
  simp only [fields_throughBytes only, Bool.and_false, Bool.false_eq_true, ite_false, unread, unsettled, Bool.or_false]
  cases w with
  | list es => cases empty
  | _ =>
    cases elements <;> simp only [Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;>
      first | (rw [runStepBind, noted]; dsimp only; rw [runStepBind, gone]) | rw [runStepBind, gone]
    all_goals simp only [fails]

/-- Clearing some places and then others clears both, when they are apart. -/
theorem Cleared.trans {rs rs' : List Ref} {a b c : Array Value} (first : Cleared rs a b)
    (second : Cleared rs' b c) (apart : ∀ r ∈ rs, ∀ q ∈ rs', RefApart q r) : Cleared (rs ++ rs') a c := by
  refine ⟨fun r mem => ?_, first.spares.trans second.spares⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨w, part, empty⟩ := first.empty r mem
    exact ⟨w, second.spares.parts r w part (apart r mem), empty⟩
  · exact second.empty r mem

/-- Clearing no place. -/
theorem Cleared.nil (store : Array Value) : Cleared [] store store := ⟨by simp, Spares.refl _ _⟩

/-- Clearing one place and then others, all apart from it, clears them all. -/
theorem Cleared.cons {α : Type} {ref : α → Ref} {x : α} {xs : List α} {a b c : Array Value}
    (first : Cleared [ref x] a b) (rest : Cleared (xs.map ref) b c) (apart : ∀ y ∈ xs, RefApart (ref x) (ref y)) :
    Cleared ((x :: xs).map ref) a c :=
  first.trans rest fun r mem q mem' => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem'
    simp only [List.mem_singleton] at mem
    subst mem
    exact (apart b hb).symm

/-- Actions that each destroy a place of their own that may be destroyed,
run in order, leave nothing in those places and change no part apart from
them. -/
theorem destroyEach {α : Type} {destroy : Value → EvalM Unit} {act : α → EvalM Unit} {ref : α → Ref}
    {ifPresent : α → Bool} (xs : List α) (apart : xs.Pairwise fun a b => RefApart (ref a) (ref b))
    (step : ∀ a ∈ xs, ∀ s : Machine, Due destroy s.store (ref a) (ifPresent a) →
      Executes (act a) s (fun _ store => Cleared [ref a] s.store store))
    (m : Machine) (due : ∀ a ∈ xs, Due destroy m.store (ref a) (ifPresent a)) :
    Executes (xs.forM act) m (fun _ store => Cleared (xs.map ref) m.store store) := by
  induction xs generalizing m with
  | nil => exact Executes.pure (Cleared.nil _)
  | cons x xs ih =>
    rw [List.pairwise_cons] at apart
    rw [List.forM]
    refine (step x (.head _) m (due x (.head _))).bind fun _ s first => ?_
    refine (ih apart.2 (fun a mem => step a (.tail _ mem)) s
      (fun b mem => (due b (.tail _ mem)).spared first.spares (by simpa using apart.1 b mem))).weaken
      fun _ _ rest => first.cons rest apart.1

/-- A place reached by fields holds nothing only as other variables do: it does
not lie in memory with a number of places. -/
theorem nothingAt_fields {prog : Program} {m : Machine} {r : Ref} {w : Value} (only : FieldsOnly r.path)
    (part : partAt m.store r = some w) : ReadOnly (nothingAt prog r) m false := by
  have look : ReadOnly (inspectRef r) m w := .ofStep fun depth => inspectRun (m := {m with depth, deferred := []}) part
  have held : (w.empty && (m.store[r.loc]? matches some (.list ..))) = false := by
    obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
    rw [slot]
    cases v with
    | list es cap =>
      cases path : r.path with
      | nil => rw [path] at get; cases get; rfl
      | cons s rest =>
        obtain ⟨f, rfl⟩ := only s (path ▸ .head _)
        rw [path] at get
        cases get
    | _ => simp
  unfold nothingAt
  refine look.bind ?_
  refine ReadOnly.bind (a := (m.book.arrays[r.loc]? matches some (.array ..)) &&
    (m.store[r.loc]? matches some (.list ..))) (.ofStep (x := inMemory r) fun _ => rfl) ?_
  have none : (w.empty && ((m.book.arrays[r.loc]? matches some (.array ..)) &&
      (m.store[r.loc]? matches some (.list ..)))) = false := by
    rw [Bool.and_left_comm, held, Bool.and_false]
  simp only [none, Bool.false_eq_true, ite_false]
  exact ReadOnly.pure _ _

/-- The drops that an operation makes, `dropAll`: the values of places that
share no part, each due, are destroyed in order. -/
theorem dropAllDue {prog : Program} {fuel : Nat} {env : Env} {m : Machine} {ref : Place → Ref} {ps : List Place}
    (located : ∀ p ∈ ps, ∀ n (s : Machine), ReadOnly (placeRef prog n env p) s (ref p))
    (apart : ps.Pairwise fun p q => RefApart (ref p) (ref q))
    (due : ∀ n, fuel = n + 1 → ∀ p ∈ ps, Due (destroy prog n) m.store (ref p) false) :
    Executes (dropAll prog fuel env ps) m (fun _ store => Cleared (ps.map ref) m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [dropAll]
    exact (destroyEach (ifPresent := fun _ => false) ps apart
      (fun p mem s due => (located p mem n s).bindExec (by
        obtain ⟨only, w, part, -⟩ := id due
        refine (nothingAt_fields only part).bindExec ?_
        exact destroyDue due)) m (due n rfl)).nested 1

/-- Visiting a list and acting on the elements that a test selects acts on
the selected ones in order. -/
theorem forM_filter {α : Type} (act : α → EvalM Unit) (c : α → Bool) (xs : List α) :
    (xs.forM fun x => if c x then act x else pure ()) = (xs.filter c).forM act := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : c x
    · simp only [List.forM, h, Bool.false_eq_true, ite_false, pure_bind, not_false_eq_true,
        List.filter_cons_of_neg, ih]
    · simp only [List.forM, h, ite_true, List.filter_cons_of_pos, ih]

/-- What a function still owns when it returns: its owned variables, which
share no part, each whole or empty, are destroyed in the order of their
declaration. Nothing else changes. -/
theorem destroyOwnedDue {prog : Program} {fuel : Nat} {env : Env} {m : Machine}
    (apart : (env.filter (·.2.owned)).Pairwise fun a b => RefApart a.2.ref b.2.ref)
    (due : ∀ n, fuel = n + 1 → ∀ x ∈ env, x.2.owned = true → Due (destroy prog n) m.store x.2.ref true) :
    Executes (destroyOwned prog fuel env) m
      (fun _ store => Cleared ((env.filter (·.2.owned)).map (·.2.ref)) m.store store) := by
  cases fuel with
  | zero => rw [destroyOwned]; exact Executes.out _ _
  | succ n =>
    rw [destroyOwned]
    refine Executes.nested 1 ?_
    have visit := forM_filter (fun x : Name × Binding => destroyRef x.2.ref (destroy prog n) (ifPresent := true))
      (·.2.owned) env.reverse
    refine (visit ▸ destroyEach (destroy := destroy prog n) (ref := fun x : Name × Binding => x.2.ref)
      (ifPresent := fun _ => true) (env.reverse.filter (·.2.owned)) ?_ (fun _ _ _ due => destroyDue due) m ?_).weaken
      fun _ _ ⟨empty, spares⟩ => ⟨?_, spares.mono ?_⟩
    · rw [List.filter_reverse, List.pairwise_reverse]
      exact apart.imp RefApart.symm
    · intro x mem
      obtain ⟨mem, owned⟩ := List.mem_filter.mp mem
      exact due n rfl x (List.mem_reverse.mp mem) owned
    · simpa [List.filter_reverse] using empty
    · simp [List.filter_reverse]

/-- A drop statement that elaboration inserts: the place it destroys, and
whether it first checks that the place holds a value. -/
def dropOf : Stmt → Option (Place × Bool)
  | .drop p => some (p, false)
  | .dropIfPresent p => some (p, true)
  | _ => none

end MojoGrimoire.Soundness
