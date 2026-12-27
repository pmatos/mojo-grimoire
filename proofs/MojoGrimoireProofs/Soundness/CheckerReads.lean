import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.LocationReads

/-! Successful scalar checks inspect the current frame. The type checker
may reject an expression at an earlier diagnostic, but a successful
read-only check carries both its result and the original frame. A check
may record the places that a call changes, which later operands of the
same statement are checked against, and nothing else; whatever changes it
starts with are recorded, it behaves the same. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- All successful runs from this state, with any changes recorded so
far, satisfy the postcondition and change nothing in the frame but the
changes recorded. An error needs no recovery in a soundness proof. -/
def CheckReads {α : Type} (x : CheckM α) (s : Check.State) (post : α → Prop) : Prop :=
  ∀ c a s', x.run {s with changes := c} = .ok (a, s') → s' = {s with changes := s'.changes} ∧ post a

/-- How the operation that the checker is in reads its operands: whether an
operand's late getters wait for the operation, where the changes that wait
start, whether a list literal stands, and whether such a getter raises where nothing may. -/
structure Booking where
  slotted : Bool
  slotFrom : Nat
  standing : Bool
  owed : Bool

/-- The state `s` inside an operation booked as `k`. Checking an operand
gives the same in each, since an operand of the fragment has no late getter
and no list literal. -/
abbrev booked (s : Check.State) (k : Booking) : Check.State :=
  {s with slotted := k.slotted, slotFrom := k.slotFrom, standing := k.standing, owed := k.owed}

namespace CheckReads

theorem pure {α : Type} {post : α → Prop} {a : α} (s : Check.State) (p : post a) :
    CheckReads (Pure.pure a) s post := by
  intro c b s' h
  change Except.ok (ε := CheckError) (a, {s with changes := c}) = .ok (b, s') at h
  cases h
  exact ⟨rfl, p⟩

theorem bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {P Q}
    (h : CheckReads x s P) (k : ∀ a, P a → CheckReads (f a) s Q) :
    CheckReads (x >>= f) s Q := by
  intro c b s' ok
  change (x {s with changes := c}).bind _ = _ at ok
  cases hx : x {s with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, sa⟩ := pair
    obtain ⟨eq, ha⟩ := h c a sa hx
    have next : (f a).run sa = .ok (b, s') := by simpa [hx, Except.bind, StateT.run] using ok
    rw [eq] at next
    exact k a ha sa.changes b s' next

/-- A check that succeeds exactly where one that reads does reads too. -/
theorem agrees {α : Type} {x y : CheckM α} {s} {post : α → Prop} (h : CheckReads x s post)
    (same : SameOk y x) : CheckReads y s post :=
  fun c a s' ok => h c a s' ((same _ _).mp ok)

/-- A check that leaves the state as it was changes nothing but the
changes recorded: it reads the state. -/
theorem ofReadOnly {α : Type} {x : CheckM α} (h : CallInput.ReadOnly x) (s : Check.State) :
    CheckReads x s (fun _ => True) := by
  intro c a s' ok
  obtain rfl := h _ _ _ ok
  exact ⟨rfl, trivial⟩

theorem fail {α : Type} {s} {post : α → Prop} (err : CheckError) :
    CheckReads (throw err) s post := by
  intro c a s' h
  contradiction

/-- Getting the state gives the frame, with the changes recorded so far. -/
theorem get (s : Check.State) : CheckReads get s (fun r => r = {s with changes := r.changes}) := by
  intro c a s' ok
  change Except.ok (ε := CheckError) ({s with changes := c}, {s with changes := c}) = .ok (a, s') at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- A check that gets the state reads it when what follows reads it from
the frame with any changes recorded. -/
theorem bindGet {β : Type} {f : Check.State → CheckM β} {s} {Q}
    (k : ∀ c, CheckReads (f {s with changes := c}) s Q) : CheckReads (MonadState.get >>= f) s Q := by
  apply bind (get s)
  intro r hr
  rw [hr]
  exact k r.changes

theorem lift {α : Type} (s : Check.State) (r : Except CheckError α) :
    CheckReads (Check.lift r) s (fun a => r = .ok a) := by
  cases r with
  | ok a => exact pure s rfl
  | error e => exact fail e

theorem weaken {α : Type} {x : CheckM α} {s} {P Q : α → Prop}
    (h : CheckReads x s P) (k : ∀ a, P a → Q a) : CheckReads x s Q := by
  intro c a s' ok
  obtain ⟨state, p⟩ := h c a s' ok
  exact ⟨state, k a p⟩

theorem catchAll {α : Type} {x : CheckM α} {s} {handler : CheckError → CheckM α} {P}
    (h : CheckReads x s P) (k : ∀ e, CheckReads (handler e) s P) :
    CheckReads (tryCatch x handler) s P := by
  intro c a s' ok
  change Except.tryCatch (x {s with changes := c}) (fun e => handler e {s with changes := c}) = _ at ok
  cases hx : x {s with changes := c} with
  | ok pair => rw [hx, Except.tryCatch] at ok; cases ok; exact h _ _ _ hx
  | error e => apply k e c _ _; simpa [hx, Except.tryCatch, StateT.run] using ok

theorem flowThrow (err : CheckError) (s : Check.State) : CheckReads (Check.flowThrow err) s (fun _ => True) := by
  unfold Check.flowThrow flowThrowAt flowCheckAt
  apply bindGet
  intro c
  split
  · exact fail _
  · exact pure _ trivial

/-- The error of a use of a call's value, which a statement or `len`
checks, reads the state when the call has no method at its top. -/
theorem deadCall (prog : Program) (s : Check.State) (f : Name) (args : List Expr) :
    CheckReads (Check.deadCall prog (.call f args)) s (fun _ => True) := by
  rw [Check.deadCall]
  simp only [findVar]
  apply bindGet
  intro c
  split
  · exact pure _ trivial
  · exact pure _ trivial

/-- Rejecting the use of a call's value reads the state. -/
theorem deadValue (prog : Program) (s : Check.State) (e : Expr) (noMethod : ∀ p m args, e ≠ .method p m args)
    (noDrops : ∀ e' pre early post, e ≠ .withDrops e' pre early post) :
    CheckReads (Check.deadValue prog e) s (fun _ => True) := by
  have dead : CheckReads (Check.deadCall prog e) s (fun _ => True) := by
    cases e with
    | call f args => exact deadCall prog s f args
    | method p m args => exact absurd rfl (noMethod p m args)
    | withDrops e' pre early post => exact absurd rfl (noDrops e' pre early post)
    | _ => exact pure _ trivial
  unfold Check.deadValue
  apply bind dead
  intro d _
  cases d with
  | some err => exact flowThrow err s
  | none => exact pure _ trivial

theorem rejectAfter {α : Type} (x : CheckM Unit) (err : CheckError) {s} {P : α → Prop} :
    CheckReads (Check.rejectAfter x err) s P := by
  intro c a s' h
  change ((inTypePhase x) {s with changes := c}).bind _ = _ at h
  cases hx : inTypePhase x {s with changes := c} with
  | ok pair => cases pair; simp [hx, Except.bind] at h; contradiction
  | error e => simp [hx, Except.bind] at h

/-- A check whose second step never succeeds, from any state, never
succeeds, whatever its first step does. -/
theorem afterAny {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {P : β → Prop}
    (k : ∀ a st, CheckReads (f a) st (fun _ => False)) : CheckReads (x >>= f) s P := by
  intro c b s' ok
  change (x {s with changes := c}).bind _ = _ at ok
  cases hx : x {s with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, sa⟩ := pair
    exact (k a sa sa.changes b s' (by simpa [hx, Except.bind, StateT.run] using ok)).2.elim

theorem rejectMisfit (misfit : Option CheckError) (x : CheckM Unit) (s : Check.State) :
    CheckReads (Check.rejectMisfit misfit x) s (fun _ => True) := by
  cases misfit with
  | none => exact pure s trivial
  | some e => exact rejectAfter x e

theorem typedFirst {α : Type} {x : CheckM α} {s} {P} (pre : CheckM Unit)
    (h : CheckReads x s P) : CheckReads (Check.typedFirst pre x) s P := by
  apply catchAll h
  intro e
  split
  · exact rejectAfter pre e
  · exact fail e

/-- The retry of `copyLast` after an implicit copy never succeeds: it reruns
the check only to report what else it rejects, then fails. -/
theorem copyLastRetry {α : Type} (x : CheckM α) (err : CheckError) (s : Check.State) :
    CheckReads (do
      unless err matches .implicitCopy _ | .recursiveStruct _ do throw err
      modify ({ · with copyChecks := false })
      discard x
      throw err : CheckM α) s (fun _ => False) := by
  repeat' first | exact fail _ | (apply afterAny; intro _ _) | split

theorem copyLast {α : Type} {x : CheckM α} {s} {P} (h : CheckReads x s P) :
    CheckReads (Check.copyLast x) s P :=
  catchAll h fun err => (copyLastRetry x err s).weaken fun _ f => f.elim

/-- A handler that ends by throwing never succeeds, so the check reads what
it reads without the handler. -/
theorem rethrow {α : Type} {x : CheckM α} {s} {P} (error : CheckError → CheckM CheckError)
    (h : CheckReads x s P) : CheckReads (tryCatch x fun err => do throw (← error err)) s P :=
  catchAll h fun _ => afterAny fun _ _ => fail _

/-- Putting a misfit before the copies does not change what a check reads. -/
theorem misfitBeforeCopies {α : Type} {x : CheckM α} {s} {P} (typing : CheckM Unit)
    (h : CheckReads x s P) : CheckReads (Check.misfitBeforeCopies typing x) s P := by
  refine catchAll h fun err => ?_
  dsimp only
  split
  · exact afterAny fun _ _ => afterAny fun _ _ => fail _
  · exact afterAny fun _ _ => fail _

/-- Deferring the errors of a match does not change what it reads. -/
theorem deferMatch {α : Type} {x : CheckM α} {s} {P} (rest : CheckError → CheckM Unit)
    (h : CheckReads x s P) : CheckReads (Check.deferMatch rest x) s P :=
  rethrow _ h

/-- Deferring the errors of a match, when something follows it, does not
change what it reads. -/
theorem deferMatch? {α : Type} {x : CheckM α} {s} {P} (rest : Option (CheckError → CheckM Unit))
    (typing : CheckM Unit) (h : CheckReads x s P) :
    CheckReads (Check.deferMatch? rest typing x) s P := by
  cases rest with
  | none => exact h
  | some rest => exact rethrow _ h

/-- Putting off the errors of the last part of a check does not change what
the check reads. -/
theorem deferTail {α β : Type} {x : CheckM α} {y : α → CheckM β} {s} {P : β → Prop}
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) (h : CheckReads (x >>= y) s P) :
    CheckReads (x >>= fun a => Check.deferMatch? rest typing (y a)) s P := by
  cases rest with
  | none => exact h
  | some rest =>
    intro c b s' ok
    change (x {s with changes := c}).bind _ = _ at ok
    cases hx : x {s with changes := c} with
    | error err => simp [hx, Except.bind] at ok
    | ok pair =>
      obtain ⟨a, mid⟩ := pair
      rw [hx] at ok
      change Except.tryCatch (y a mid) _ = _ at ok
      cases hy : y a mid with
      | ok pair =>
        rw [hy] at ok
        cases ok
        refine h c b s' ?_
        change (x {s with changes := c}).bind _ = _
        rw [hx]
        exact hy
      | error err =>
        rw [hy] at ok
        exact ((afterAny fun _ _ => fail _ : CheckReads (do
          throw (← deferredError rest (y a) err (inTypePhase typing))) mid (fun _ => False))
            mid.changes b s' ok).2.elim

/-- An operation checks its operands with its slots open, and what follows
them once they are closed again. In between no change waits for it: its
operands defer none. -/
theorem operation {α β : Type} {x : CheckM α} {f : α → CheckM β} {s : Check.State} {P Q}
    (h : CheckReads x {s with slotted := true, slotFrom := s.deferred.size, owed := false} P)
    (k : ∀ a, P a → CheckReads (f a) {s with slotFrom := s.deferred.size, owed := false} Q) :
    CheckReads (Check.operation x f) s Q := by
  intro c b s' ok
  change (x {{s with slotted := true, slotFrom := s.deferred.size, owed := false} with changes := c}).bind _ = _ at ok
  cases hx : x {{s with slotted := true, slotFrom := s.deferred.size, owed := false} with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, sa⟩ := pair
    obtain ⟨eq, ha⟩ := h c a sa hx
    rw [hx] at ok
    change (f a {sa with slotted := s.slotted}).bind _ = _ at ok
    have at' : ({sa with slotted := s.slotted} : Check.State) =
        {{s with slotFrom := s.deferred.size, owed := false} with changes := sa.changes} := by rw [eq]
    rw [at'] at ok
    cases hf : f a {{s with slotFrom := s.deferred.size, owed := false} with changes := sa.changes} with
    | error err => simp [hf, Except.bind] at ok
    | ok pair =>
      obtain ⟨b', sb⟩ := pair
      obtain ⟨eq', hb⟩ := k a ha sa.changes b' sb hf
      have free : sb.owed = false := by rw [eq']
      rw [hf] at ok
      have reads : Check.rejectOwed sb = .ok ((), sb) := by
        simp [Check.rejectOwed, free, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure,
          MonadState.get, getThe, MonadStateOf.get, StateT.get]
      replace ok : Except.ok (ε := CheckError) (b', {sb with slotFrom := s.slotFrom, owed := s.owed || sb.owed}) = .ok (b, s') := by
        cases slots : s.slotted <;> simp only [slots] at ok
        · change (Check.rejectOwed sb).bind _ = _ at ok
          rw [reads] at ok
          exact ok
        · exact ok
      cases ok
      exact ⟨by rw [free, Bool.or_false, eq'], hb⟩

/-- Running with other late getters waiting reads the state when the check does. -/
theorem slotted {α : Type} {x : CheckM α} {s : Check.State} {P} (b : Bool)
    (h : CheckReads x {s with slotted := b} P) : CheckReads (withSlotted b x) s P := by
  intro c a s' ok
  change (x {{s with slotted := b} with changes := c}).bind _ = _ at ok
  cases hx : x {{s with slotted := b} with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a', t⟩ := pair
    obtain ⟨eq, ha⟩ := h c a' t hx
    rw [hx] at ok
    cases ok
    exact ⟨by rw [eq], ha⟩

/-- Rejecting an operand that raises where nothing may reads the state. -/
theorem rejectOwed (s : Check.State) : CheckReads Check.rejectOwed s fun _ => True := by
  unfold Check.rejectOwed
  refine bindGet fun c => ?_
  split
  · exact fail _
  · exact pure s trivial

/-- A check that some states skip reads the state when it and what follows do. -/
theorem unlessBind {α : Type} {c : Prop} [Decidable c] {x : CheckM Unit} {rest : CheckM α} {s : Check.State} {P}
    (h : CheckReads x s fun _ => True) (k : CheckReads rest s P) : CheckReads (do
      unless c do x
      rest) s P := by
  dsimp only
  split
  · exact k
  · exact bind h fun _ _ => k

/-- A check of an argument reads the state when it does wherever a list
literal that stands may hold the argument. -/
theorem asElement {α : Type} {x : CheckM α} {s : Check.State} {P} (callee : Name) (e : Expr)
    (h : ∀ b, CheckReads x {s with standing := b} P) : CheckReads (Check.asElement callee e x) s P := by
  intro c a s' ok
  change (withStanding (s.standing && elementCallee callee && builtInTurn e) x) {s with changes := c} = _ at ok
  generalize (s.standing && elementCallee callee && builtInTurn e) = b at ok
  change (x {{s with standing := b} with changes := c}).bind _ = _ at ok
  cases hx : x {{s with standing := b} with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a', t⟩ := pair
    obtain ⟨eq, ha⟩ := h b c a' t hx
    rw [hx] at ok
    cases ok
    exact ⟨by rw [eq], ha⟩

/-- A loop whose body only reads changes nothing but the changes recorded. -/
theorem forIn_unit {α : Type} {s : Check.State} (xs : List α)
    (f : α → PUnit → CheckM (ForInStep PUnit))
    (h : ∀ x ∈ xs, CheckReads (f x PUnit.unit) s (fun _ => True)) :
    CheckReads (forIn xs PUnit.unit f) s (fun _ => True) := by
  induction xs with
  | nil => exact CheckReads.pure _ trivial
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply CheckReads.bind (h x (.head _))
    intro step _
    cases step with
    | done => exact CheckReads.pure _ trivial
    | yield b => exact ih (fun y mem => h y (.tail _ mem))

/-- A loop whose body only reads, and never stops early, gives what its body
gives for each element. -/
theorem forIn_each {α : Type} {s : Check.State} {P : α → Prop} (xs : List α)
    (f : α → PUnit → CheckM (ForInStep PUnit))
    (h : ∀ x ∈ xs, CheckReads (f x PUnit.unit) s (fun step => step = .yield PUnit.unit ∧ P x)) :
    CheckReads (forIn xs PUnit.unit f) s (fun _ => ∀ x ∈ xs, P x) := by
  induction xs with
  | nil => exact CheckReads.pure _ (fun _ mem => nomatch mem)
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply CheckReads.bind (h x (.head _))
    rintro _ ⟨rfl, holds⟩
    refine (ih fun y mem => h y (.tail _ mem)).weaken fun _ all y mem => ?_
    rcases List.mem_cons.mp mem with rfl | later
    · exact holds
    · exact all y later

end CheckReads

/-- Every successful run of the check `x` from the state `s` gives a result
and a state that satisfy `Q`. -/
def CheckDoes {α : Type} (x : CheckM α) (s : Check.State) (Q : α → Check.State → Prop) : Prop :=
  ∀ a s', x.run s = .ok (a, s') → Q a s'

namespace CheckDoes

/-- A check that only reads satisfies what it gives at a state that differs
from the one it starts from only in the changes recorded. -/
theorem ofReads {α : Type} {x : CheckM α} {s} {P : α → Prop} {Q : α → Check.State → Prop}
    (h : CheckReads x s P) (k : ∀ a s', s' = {s with changes := s'.changes} → P a → Q a s') :
    CheckDoes x s Q := by
  intro a s' ok
  obtain ⟨eq, p⟩ := h s.changes a s' ok
  exact k a s' eq p

/-- Two checks in sequence satisfy what the second gives from every result
and state of the first. -/
theorem bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {Q R}
    (h : CheckDoes x s Q) (k : ∀ a mid, Q a mid → CheckDoes (f a) mid R) :
    CheckDoes (x >>= f) s R := by
  intro b s' ok
  change (x s).bind _ = _ at ok
  cases hx : x s with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    exact k a mid (h a mid hx) b s' (by simpa [hx, Except.bind, StateT.run] using ok)

/-- A check with a handler for its errors satisfies what both the check and
every run of the handler from the starting state give. -/
theorem catchAll {α : Type} {x : CheckM α} {s} {handler : CheckError → CheckM α} {Q}
    (h : CheckDoes x s Q) (k : ∀ e, CheckDoes (handler e) s Q) :
    CheckDoes (tryCatch x handler) s Q := by
  intro a s' ok
  change Except.tryCatch (x s) (fun e => handler e s) = _ at ok
  cases hx : x s with
  | ok pair => rw [hx, Except.tryCatch] at ok; cases ok; exact h _ _ hx
  | error e => apply k e _ _; simpa [hx, Except.tryCatch, StateT.run] using ok

/-- A check that never succeeds satisfies every postcondition. -/
theorem never {α : Type} {x : CheckM α} {s} {Q : α → Check.State → Prop}
    (h : CheckReads x s (fun _ => False)) : CheckDoes x s Q :=
  ofReads h fun _ _ _ f => f.elim

/-- A check that copies last satisfies what the check gives: the retry
after an implicit copy never succeeds. -/
theorem copyLast {α : Type} {x : CheckM α} {s} {Q} (h : CheckDoes x s Q) :
    CheckDoes (Check.copyLast x) s Q :=
  catchAll h fun err => never (CheckReads.copyLastRetry x err s)

end CheckDoes

end MojoGrimoire.Soundness
