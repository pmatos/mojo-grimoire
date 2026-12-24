import MojoGrimoireProofs.Soundness.CallFrame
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

/-- Sparing nothing but the places `rs` spares what is outside any places that include them. -/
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

/-- Inspecting the part that a reference names gives it, with no change,
whether or not it holds a value. -/
theorem inspectRun {m : Machine} {r : Ref} {w : Value} (part : partAt m.store r = some w) :
    (inspectRef r).run m = (.ok w, m) := by
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  have state : (MonadState.get : EvalM Machine) m = (.ok m, m) := rfl
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.part_get get]
  rfl

/-- Writing a part that the path of a reference leads to replaces it in
its cell. -/
theorem writeRun {m : Machine} {r : Ref} {v v' w : Value} (slot : m.store[r.loc]? = some v)
    (set : v.put r.path w = some v') (writable : Writable m) :
    (writeRef r w).run m = (.ok (), {m with store := m.store.set! r.loc v'}) := by
  unfold writeRef
  rw [runReadBind, runGet]
  simp only [show m.book.readOnly = [] from writable, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [runReadBind, runGet]
  simp only [slot, Value.put_set set]
  rfl

/-- The value `v` holds something, and destroying it with `destroy` is safe
from any state and changes no part of the store. -/
def Destroys (destroy : Value → EvalM Unit) (v : Value) : Prop :=
  v.empty = false ∧ ∀ s : Machine, Executes (destroy v) s (fun _ store => Spares [] s.store store)

/-- The places `rs` hold nothing in the store `new`, which spares every
part of `old` apart from them. -/
structure Cleared (rs : List Ref) (old new : Array Value) : Prop where
  empty : ∀ r ∈ rs, ∃ w, partAt new r = some w ∧ w.empty = true
  spares : Spares rs old new

/-- The place `r` may be destroyed: it holds a value that `destroy`
destroys, or it holds nothing and the destruction is conditional. -/
def Due (destroy : Value → EvalM Unit) (store : Array Value) (r : Ref) (ifPresent : Bool) : Prop :=
  ∃ w, partAt store r = some w ∧ (Destroys destroy w ∨ ifPresent = true ∧ w.empty = true)

/-- What is due in a store is due in any store that spares it. -/
theorem Due.spared {destroy : Value → EvalM Unit} {old new : Array Value} {r : Ref} {ifPresent : Bool}
    {rs : List Ref} (due : Due destroy old r ifPresent) (spares : Spares rs old new)
    (away : ∀ q ∈ rs, RefApart q r) : Due destroy new r ifPresent :=
  let ⟨w, part, ok⟩ := due
  ⟨w, spares.parts r w part away, ok⟩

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

/-- A drop statement that elaboration inserts: the place it destroys, and
whether it first checks that the place holds a value. -/
def dropOf : Stmt → Option (Place × Bool)
  | .drop p => some (p, false)
  | .dropIfPresent p => some (p, true)
  | _ => none

end MojoGrimoire.Soundness
