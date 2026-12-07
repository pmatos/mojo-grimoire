import MojoGrimoire.Soundness.CallFrame
import MojoGrimoire.Soundness.ValuePart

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

/-- The part of the store that the reference `r` names. -/
def partAt (store : Array Value) (r : Ref) : Option Value := store[r.loc]?.bind (·.get r.path)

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
  have part := h.parts ⟨i, []⟩ old[i] (by simp [partAt, lt, Value.get]) (by simp)
  simp only [partAt, Option.bind_eq_some_iff, Value.get, Option.some.injEq] at part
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
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, get]
  rfl

/-- Writing a part that the path of a reference leads to replaces it in
its cell. -/
theorem writeRun {m : Machine} {r : Ref} {v v' w : Value} (slot : m.store[r.loc]? = some v)
    (set : v.set r.path w = some v') :
    (writeRef r w).run m = (.ok (), {m with store := m.store.set! r.loc v'}) := by
  have state : (MonadState.get : EvalM Machine) m = (.ok m, m) := rfl
  simp [writeRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, set]
  rfl

/-- Writing a part that the path of a reference does not lead to is stuck. -/
theorem writeStuck {m : Machine} {r : Ref} {v w : Value} (slot : m.store[r.loc]? = some v)
    (set : v.set r.path w = none) :
    (writeRef r w).run m = (.error (.error (.stuck "no such part")), m) := by
  have state : (MonadState.get : EvalM Machine) m = (.ok m, m) := rfl
  simp [writeRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, set]
  rfl

/-- Writing over a part that holds something puts the new value there, and
changes no part apart from it. -/
theorem writePart {m : Machine} {r : Ref} {u : Value} (part : partAt m.store r = some u)
    (present : u ≠ .uninit) (w : Value) :
    Executes (writeRef r w) m (fun _ store => partAt store r = some w ∧ Spares [r] m.store store) := by
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨v', set⟩ := set_of_get w r.path get present
  have lt := (getElem?_eq_some_iff.mp slot).choose
  suffices written : partAt (m.store.set! r.loc v') r = some w ∧ Spares [r] m.store (m.store.set! r.loc v') by
    intro depth
    rw [writeRun (m := {m with depth}) slot set]
    exact ⟨rfl, written⟩
  refine ⟨?_, by simp, fun q x old away => ?_⟩
  · simp [partAt, lt, get_set w r.path set]
  · obtain ⟨c, cell, inner⟩ := Option.bind_eq_some_iff.mp old
    by_cases same : r.loc = q.loc
    · have paths := (away r (.head _)).resolve_left (fun ne => ne same)
      rw [← same, slot] at cell
      cases cell
      simp [partAt, ← same, lt, get_set_apart w r.path q.path paths set, inner]
    · simp [partAt, Array.getElem?_setIfInBounds_ne same, cell, inner]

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

/-- Destroying a place that may be destroyed leaves nothing in it and
changes no part apart from it. -/
theorem destroyDue {destroy : Value → EvalM Unit} {m : Machine} {r : Ref} {ifPresent : Bool}
    (due : Due destroy m.store r ifPresent) :
    Executes (destroyRef r destroy ifPresent) m (fun _ store => Cleared [r] m.store store) := by
  obtain ⟨w, part, ok⟩ := due
  unfold destroyRef
  refine ReadOnly.bindExec (fun depth => .inl (inspectRun (m := {m with depth}) part)) ?_
  rcases ok with ⟨present, safe⟩ | ⟨rfl, empty⟩
  · simp only [present, Bool.and_false, Bool.false_eq_true, ite_false]
    refine (writePart part (by rintro rfl; cases present) w.blank).bind fun _ s ⟨now, spares⟩ => ?_
    refine (safe s).weaken fun _ store kept => ⟨?_, (spares.trans kept)⟩
    simpa using ⟨w.blank, kept.parts r _ now (by simp), blank_empty w⟩
  · simp only [empty, Bool.and_self, ite_true]
    exact Executes.pure ⟨by simpa using ⟨w, part, empty⟩, Spares.refl _ _⟩

/-- A strict destruction of a place that holds nothing is stuck once there
is fuel for it, so a run that is never stuck makes no such destruction. -/
theorem destroyed_once {prog : Program} {fuel : Nat} {m : Machine} {r : Ref} {w : Value}
    (part : partAt m.store r = some w) (empty : w.empty = true) :
    ∃ what, ((destroyRef r (destroy prog (fuel + 1))).run m).1 = .error (.error (.stuck what)) := by
  unfold destroyRef
  rw [runReadBind, inspectRun part]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  rw [runReadBind]
  cases set : v.set r.path w.blank with
  | none => exact ⟨_, by rw [writeStuck slot set]⟩
  | some v' =>
    refine ⟨"destroying an uninitialized value", ?_⟩
    rw [writeRun slot set]
    simp only [destroy, empty, ite_true]
    rfl

/-- A read of a place that holds nothing is stuck, so a run that is never
stuck reads no place after a destruction has emptied it. -/
theorem read_destroyed {m : Machine} {r : Ref} {w : Value} (part : partAt m.store r = some w)
    (empty : w.empty = true) (elements : Bool) :
    ((readRef r elements).run m).1 =
      .error (.error (.stuck "reading an uninitialized or destroyed value")) := by
  have unread := empty_unreadable w empty
  unfold readRef
  rw [runReadBind, inspectRun part]
  cases w with
  | list es => cases empty
  | _ => simp [readValue, unread]; rfl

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
      (fun p mem s due => (located p mem n s).bindExec (destroyDue due)) m (due n rfl)).nested 1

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

/-- One inserted drop statement destroys its place, and keeps the variables
in scope. -/
theorem dropStmtDue {prog : Program} {fuel : Nat} {refs : Bool} {env : Env} {m : Machine} {s : Stmt}
    {p : Place} {ifPresent : Bool} {r : Ref} (stmt : dropOf s = some (p, ifPresent))
    (located : ∀ n (s : Machine), ReadOnly (placeRef prog n env p) s r)
    (due : ∀ n < fuel, Due (destroy prog n) m.store r ifPresent) :
    Executes (execStmt prog fuel refs env s) m (fun env' store => env' = env ∧ Cleared [r] m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    cases s <;> simp only [dropOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at stmt
    case drop q =>
      obtain ⟨rfl, rfl⟩ := stmt
      rw [execStmt]
      refine Executes.nested 1 (Executes.bind ?_ fun _ _ h => Executes.pure ⟨rfl, h⟩)
      exact dropAllDue (ref := fun _ => r) (by simpa using located) (by simp)
        fun k eq => by simpa using due k (by omega)
    case dropIfPresent q =>
      obtain ⟨rfl, rfl⟩ := stmt
      rw [execStmt]
      refine Executes.nested 1 ?_
      exact (located n m).bindExec ((destroyDue (due n (Nat.lt_succ_self n))).bind fun _ _ h =>
        Executes.pure ⟨rfl, h⟩)

/-- A block that starts with inserted drops of places that share no part,
each due, destroys them in order, and then runs the rest of the block from
the store they leave. -/
theorem dropsThen {α : Type} {prog : Program} {refs : Bool} {env : Env} {rest : List Stmt} {stmt : α → Stmt}
    {ref : α → Ref} {post : Env → Array Value → Prop} {ret : Result → Array Value → Prop} (xs : List α) :
    ∀ (fuel : Nat) (m : Machine),
      (∀ x ∈ xs, ∃ p ifPresent, dropOf (stmt x) = some (p, ifPresent) ∧
        (∀ n (s : Machine), ReadOnly (placeRef prog n env p) s (ref x)) ∧
        ∀ n < fuel, Due (destroy prog n) m.store (ref x) ifPresent) →
      (xs.Pairwise fun a b => RefApart (ref a) (ref b)) →
      (∀ n ≤ fuel, ∀ s : Machine, Cleared (xs.map ref) m.store s.store →
        Executes (execBlock prog n refs env rest) s post ret) →
      Executes (execBlock prog fuel refs env (xs.map stmt ++ rest)) m post ret := by
  induction xs with
  | nil => exact fun fuel m _ _ next => next fuel (Nat.le_refl _) m (Cleared.nil _)
  | cons x xs ih =>
    intro fuel m due apart next
    cases fuel with
    | zero => rw [execBlock]; exact Executes.out _ _
    | succ n =>
      rw [List.pairwise_cons] at apart
      rw [List.map_cons, List.cons_append, execBlock]
      obtain ⟨p, ifPresent, drop, located, ready⟩ := due x (.head _)
      refine (dropStmtDue drop located fun k lt => ready k (by omega)).noReturn.bind ?_
      rintro env' s ⟨rfl, first⟩
      refine ih n s (fun y mem => ?_) apart.2 fun k le t rest => next k (by omega) t ?_
      · obtain ⟨q, g, drop, located, ready⟩ := due y (.tail _ mem)
        exact ⟨q, g, drop, located, fun k lt =>
          (ready k (by omega)).spared first.spares (by simpa using apart.1 y mem)⟩
      · exact first.cons rest apart.1

end MojoGrimoire.Soundness
