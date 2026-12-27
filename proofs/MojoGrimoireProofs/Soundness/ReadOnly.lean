import MojoGrimoireProofs.Soundness.ScalarRead

/-!
Composition of read-only scalar evaluations. Fuel or depth exhaustion can
happen at any intermediate step. Successful reads preserve all machine
components, including the depth available to the following operand.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

theorem runReadBind {α β : Type} (x : EvalM α) (f : α → EvalM β) (m : Machine) :
    (x >>= f).solo m =
      match x.solo m with
      | (.ok a, s) => (f a).solo s
      | (.error e, s) => (.error e, s) := by
  change (Pausing.bind x f m).solo = _
  unfold Pausing.solo Pausing.bind
  cases x m <;> rfl

/-- Two steps in turn run as the first, and then the second from what it gives. -/
theorem runStepBind {α β : Type} (x : StepM α) (f : α → StepM β) (m : Machine) :
    (x >>= f).run m =
      match x.run m with
      | (.ok a, s) => (f a).run s
      | (.error e, s) => (.error e, s) := by
  change (match x.run m with | (a, s) => ExceptT.bindCont f a s) = _
  cases x.run m with
  | mk r s => cases r <;> rfl

/-- Steps in turn are the parts of an evaluation in turn. -/
theorem lift_bind {α β : Type} (x : StepM α) (f : α → StepM β) :
    (liftM (x >>= f) : EvalM β) = (liftM x : EvalM α) >>= fun a => liftM (f a) := by
  funext m
  change Pausing.ofStep (x >>= f) m = Pausing.bind (Pausing.ofStep x) (fun a => Pausing.ofStep (f a)) m
  have both := runStepBind x f m
  change (x >>= f) m = match x m with | (.ok a, s) => f a s | (.error e, s) => (.error e, s) at both
  simp only [Pausing.ofStep, Pausing.bind, both]
  rcases x m with ⟨r, s⟩
  cases r <;> rfl

/-- A value given by a step is given by the evaluation. -/
theorem lift_pure {α : Type} (a : α) : (liftM (pure a : StepM α) : EvalM α) = pure a := rfl

/-- A step that stops the run stops the evaluation. -/
theorem lift_throw {α : Type} (e : Signal) : (liftM (throw e : StepM α) : EvalM α) = throw e := rfl

/-- A step that asks for the machine gives it to the evaluation. -/
theorem lift_get : (liftM (get : StepM Machine) : EvalM Machine) = get := rfl

/-- Asking for the machine in a step gives it. -/
theorem runStepGet (m : Machine) : (get : StepM Machine).run m = (.ok m, m) := rfl

/-- Asking for the machine gives it. -/
theorem runGet (m : Machine) : (get : EvalM Machine).solo m = (.ok m, m) := rfl

/-- Two read-only computations in sequence preserve the machine and
return the second result on successful execution. -/
theorem ReadsAs.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a b}
    (first : ReadsAs x m a) (next : ReadsAs (f a) m b) :
    ReadsAs (x >>= f) m b := by
  unfold ReadsAs at *
  rw [runReadBind]
  rcases first with ok | err
  · rw [ok]
    exact next
  · right
    generalize h : x.solo m = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]

/-- A read-only computation gives the same value at each depth where its
resources suffice. Store and output are the components a read may inspect. No
raised error is on its way, so nothing waits to die after the parameters, and
there has been one thread only, so nothing is noted of what it reads. -/
def ReadOnly {α : Type} (act : EvalM α) (m : Machine) (w : α) : Prop :=
  ∀ depth, m.threads.races = none → ReadsAs act {m with depth, deferred := []} w

/-- Composition at any available depth. -/
theorem ReadOnly.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a b}
    (first : ReadOnly x m a) (next : ReadOnly (f a) m b) :
    ReadOnly (x >>= f) m b := fun d alone => (first d alone).bind (next d alone)

def releaseRead {α : Type} (levels : Nat) (a : α) : EvalM α := do
  modify fun m => {m with depth := m.depth + levels}
  pure a

theorem runReadNested {α : Type} (levels : Nat) (x : EvalM α) (m : Machine) :
    (nested levels x).solo m = if m.depth < levels then (.error (.error .outOfFuel), m)
      else (x >>= releaseRead levels).solo {m with depth := m.depth - levels} := by
  let acquire : EvalM Bool := modifyGet fun t =>
    if t.depth < levels then (false, t) else (true, {t with depth := t.depth - levels})
  have state : acquire.solo m = if m.depth < levels then (.ok false, m)
      else (.ok true, {m with depth := m.depth - levels}) := by
    change (match (if m.depth < levels then (false, m)
      else (true, {m with depth := m.depth - levels})) with
      | (take, after) => (Except.ok (ε := Signal) take, after)) = _
    by_cases h : m.depth < levels <;> simp [h]
  unfold nested
  rw [runReadBind]
  dsimp only [acquire] at state
  rw [state]
  by_cases h : m.depth < levels <;> simp only [h, ite_true, ite_false] <;> rfl

/-- Charging and releasing stack levels preserves a read-only computation.
When the charge exceeds the budget, the interpreter can stop earlier. -/
theorem ReadOnly.nested {α : Type} {x : EvalM α} {m w} (levels : Nat)
    (read : ReadOnly x m w) : ReadOnly (nested levels x) m w := by
  intro depth alone
  unfold ReadsAs
  rw [runReadNested]
  split
  · right; rfl
  · rename_i enough
    change ¬ depth < levels at enough
    simp only [runReadBind]
    rcases read (depth - levels) alone with ok | err
    · left
      rw [ok]
      change (Except.ok (ε := Signal) w, {m with depth := depth - levels + levels, deferred := []}) = _
      rw [Nat.sub_add_cancel (by omega)]
    · right
      generalize h : x.solo {m with depth := depth - levels, deferred := []} = res at err ⊢
      obtain ⟨signal, state⟩ := res
      change signal = _ at err
      rw [err]

/-- A pure result is read-only at every depth. -/
theorem ReadOnly.pure {α : Type} (a : α) (m : Machine) : ReadOnly (pure a) m a :=
  fun _ _ => .inl rfl

/-- Exhaustion is permitted at every depth. -/
theorem ReadOnly.out {α : Type} (a : α) (m : Machine) :
    ReadOnly (fail .outOfFuel) m a := fun _ _ => .inr rfl

/-- A read-only computation has a result satisfying the postcondition at
every budget at which it finishes. -/
def Gives {α : Type} (act : EvalM α) (m : Machine) (post : α → Prop) : Prop :=
  ∃ w, post w ∧ ReadOnly act m w

/-- A successful pure result satisfies its postcondition immediately. -/
theorem Gives.pure {α : Type} {a : α} {post : α → Prop} (m : Machine) (h : post a) :
    Gives (pure a) m post := ⟨a, h, ReadOnly.pure a m⟩

/-- Exhaustion gives any postcondition that some value satisfies. -/
theorem Gives.out {α : Type} {a : α} {post : α → Prop} (m : Machine) (h : post a) :
    Gives (fail .outOfFuel) m post := ⟨a, h, ReadOnly.out a m⟩

/-- A program may use a read-only result and compute the next result. -/
theorem Gives.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m q post}
    (first : Gives x m q) (next : ∀ a, q a → Gives (f a) m post) :
    Gives (x >>= f) m post := by
  obtain ⟨a, hasA, readA⟩ := first
  obtain ⟨b, hasB, readB⟩ := next a hasA
  exact ⟨b, hasB, readA.bind readB⟩

/-- Taking extra stack levels preserves the possible successful result. -/
theorem Gives.nested {α : Type} {x : EvalM α} {m q} (levels : Nat) (h : Gives x m q) :
    Gives (nested levels x) m q := by
  obtain ⟨a, hasA, read⟩ := h
  exact ⟨a, hasA, read.nested levels⟩

/-- A step with a known run gives the same as a part of an evaluation. -/
theorem ReadOnly.ofStep {α : Type} {x : StepM α} {m : Machine} {a : α}
    (run : ∀ depth, x.run {m with depth, deferred := []} = (.ok a, {m with depth, deferred := []})) :
    ReadOnly (liftM x) m a := fun depth _ => .inl ((runLift x _).trans (run depth))

/-- Nothing is noted of an access while there is one thread. -/
theorem ReadOnly.noted (r : Ref) (k : AccessKind) (header : Bool) (m : Machine) :
    ReadOnly (liftM (noteAccess r k header)) m () :=
  fun depth alone => .inl ((runLift _ _).trans (noteAccess_alone (m := {m with depth, deferred := []}) alone r k header))

/-- Nothing is noted of a write either. -/
theorem noteAccess_after {m : Machine} (alone : m.threads.races = none) {r : Ref} {k : AccessKind} {store : Array Value} :
    (do modify fun m => { m with store }; noteAccess r k : StepM Unit).run m = (.ok (), { m with store }) := by
  rw [runStepBind]
  exact noteAccess_alone (m := { m with store }) alone r k false

/-- Reading a place whose value is there gives the value. -/
theorem ReadOnly.readRef {r : Ref} {m : Machine} {w : Value} (look : ReadOnly (liftM (inspectRef r)) m w)
    (whole : w.initialized = true) (elements : Bool) : ReadOnly (liftM (readRef r elements)) m w := by
  have value : (readValue w : StepM Value) = Pure.pure w := by simp [readValue, whole]
  unfold Interp.readRef
  rw [lift_bind]
  refine look.bind ?_
  rw [value]
  cases elements <;> cases w <;> first
    | (simp [Value.initialized] at whole; done)
    | (simp only [whole, ite_true, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false, lift_bind]
       first | exact .pure _ _ | exact (ReadOnly.noted _ _ _ _).bind (.pure _ _))

/-- The value `v` may stay at `r` when it ends: it is a struct, or it is a number or a truth value in a part of a
variable (`keepsBytes`). -/
def MayStay (r : Ref) (v : Value) : Prop :=
  (∃ s fs, v = .struct s fs) ∨ r.path ≠ [] ∧ ((∃ n, v = .int n) ∨ (∃ x, v = .num x) ∨ ∃ b, v = .bool b)

/-- Whether the end of a value changes nothing is read from the machine, and
is true only of a value that may stay. -/
theorem keepsRead (r : Ref) (v : Value) (m : Machine) :
    ∃ b, ReadOnly (liftM (keepsBytes r v)) m b ∧ (b = true → MayStay r v) := by
  have part (h : (!r.path.isEmpty && m.book.places.contains r.loc) = true) : r.path ≠ [] := by
    rintro eq; simp [eq] at h
  cases v with
  | struct s fs =>
    exact ⟨m.book.arrays.contains r.loc && m.trivial.get.contains s, ReadOnly.ofStep fun _ => rfl, fun _ => .inl ⟨s, fs, rfl⟩⟩
  | int n => exact ⟨_, ReadOnly.ofStep fun _ => rfl, fun h => .inr ⟨part h, .inl ⟨n, rfl⟩⟩⟩
  | num x => exact ⟨_, ReadOnly.ofStep fun _ => rfl, fun h => .inr ⟨part h, .inr (.inl ⟨x, rfl⟩)⟩⟩
  | bool b => exact ⟨_, ReadOnly.ofStep fun _ => rfl, fun h => .inr ⟨part h, .inr (.inr ⟨b, rfl⟩)⟩⟩
  | _ => exact ⟨false, ReadOnly.ofStep fun _ => rfl, nofun⟩

/-- A list of steps in turn is a list of parts of an evaluation in turn. -/
theorem lift_mapM {α β : Type} (f : α → StepM β) : ∀ xs : List α,
    (liftM (xs.mapM f) : EvalM (List β)) = xs.mapM fun x => (liftM (f x) : EvalM β)
  | [] => by simp only [List.mapM_nil, lift_pure]
  | x :: xs => by simp only [List.mapM_cons, lift_bind, lift_pure, lift_mapM f xs]

/-- The end of a value whose place is no list's and no array's, and has no address, is never left
out. Where there is no value, the address does not matter. -/
theorem keepsBytes_unnoted {m : Machine} {r : Ref} {v : Value} (unnoted : m.book.arrays[r.loc]? = none)
    (unplaced : v.empty = true ∨ m.book.places[r.loc]? = none) : (keepsBytes r v).run m = (.ok false, m) := by
  have absent : m.book.arrays.contains r.loc = false := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, unnoted]; rfl
  unfold keepsBytes
  split
  · rw [runStepBind, runStepGet]
    simp only [absent, Bool.false_and]
    rfl
  any_goals
    have free : m.book.places.contains r.loc = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, unplaced.resolve_left (by simp [Value.empty])]; rfl
    rw [runStepBind, runStepGet]
    simp only [free, Bool.and_false]
    rfl
  rfl

end MojoGrimoire.Soundness
