import MojoGrimoire.Soundness.ScalarRead

/-!
Composition of read-only scalar evaluations. Fuel or depth exhaustion can
happen at any intermediate step. Successful reads preserve all machine
components, including the depth available to the following operand.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

theorem runReadBind {α β : Type} (x : EvalM α) (f : α → EvalM β) (m : Machine) :
    (x >>= f).run m =
      match x.run m with
      | (.ok a, s) => (f a).run s
      | (.error e, s) => (.error e, s) := by
  change (match x.run m with | (a, s) => ExceptT.bindCont f a s) = _
  cases x.run m with
  | mk r s => cases r <;> rfl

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
    generalize h : x.run m = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]

/-- A pure result is a read at any budget. -/
theorem ReadsAs.pure {α : Type} (a : α) (m : Machine) : ReadsAs (pure a) m a := .inl rfl

/-- Exhaustion is a permitted result of a scalar read. -/
theorem ReadsAs.out {α : Type} (a : α) (m : Machine) : ReadsAs (fail .outOfFuel) m a := .inr rfl

/-- A read-only computation gives the same value at each depth where its
resources suffice. Store and output are the components a read may inspect. -/
def ReadOnly {α : Type} (act : EvalM α) (m : Machine) (w : α) : Prop :=
  ∀ depth, ReadsAs act {m with depth} w

/-- Composition at any available depth. -/
theorem ReadOnly.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a b}
    (first : ReadOnly x m a) (next : ReadOnly (f a) m b) :
    ReadOnly (x >>= f) m b := fun d => (first d).bind (next d)

def releaseRead {α : Type} (levels : Nat) (a : α) : EvalM α := do
  modify fun m => {m with depth := m.depth + levels}
  pure a

theorem runReadNested {α : Type} (levels : Nat) (x : EvalM α) (m : Machine) :
    (nested levels x).run m = if m.depth < levels then (.error (.error .outOfFuel), m)
      else (x >>= releaseRead levels).run {m with depth := m.depth - levels} := by
  let acquire : EvalM Bool := modifyGet fun t =>
    if t.depth < levels then (false, t) else (true, {t with depth := t.depth - levels})
  have state : acquire.run m = if m.depth < levels then (.ok false, m)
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
  intro depth
  unfold ReadsAs
  rw [runReadNested]
  split
  · right; rfl
  · rename_i enough
    change ¬ depth < levels at enough
    simp only [runReadBind]
    rcases read (depth - levels) with ok | err
    · left
      rw [ok]
      change (Except.ok (ε := Signal) w, {m with depth := depth - levels + levels}) = _
      rw [Nat.sub_add_cancel (by omega)]
    · right
      generalize h : x.run {m with depth := depth - levels} = res at err ⊢
      obtain ⟨signal, state⟩ := res
      change signal = _ at err
      rw [err]

/-- A scalar read can be sequenced at any depth with a fresh budget. -/
theorem ReadOnly.pure {α : Type} (a : α) (m : Machine) : ReadOnly (pure a) m a :=
  fun _ => .inl rfl

/-- Exhaustion is permitted at every depth. -/
theorem ReadOnly.out {α : Type} (a : α) (m : Machine) :
    ReadOnly (fail .outOfFuel) m a := fun _ => .inr rfl

/-- A read-only computation has a result satisfying the postcondition at
every budget at which it finishes. -/
def Gives {α : Type} (act : EvalM α) (m : Machine) (post : α → Prop) : Prop :=
  ∃ w, post w ∧ ReadOnly act m w

/-- A successful pure result satisfies its postcondition immediately. -/
theorem Gives.pure {α : Type} {a : α} {post : α → Prop} (m : Machine) (h : post a) :
    Gives (pure a) m post := ⟨a, h, ReadOnly.pure a m⟩

/-- Exhaustion is allowed for any inhabited result type. -/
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

end MojoGrimoire.Soundness
