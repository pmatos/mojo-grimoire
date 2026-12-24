import MojoGrimoire.Check.TypePhase

/-!
What holds of the results of a check that succeeds (`Ok`), shown step by
step: for a sequence, a choice, a caught error and the loops of `Except`.
-/

namespace MojoGrimoire.Check.StructsAccepted

variable {ε α β σ : Type}

/-- If the check succeeds, then its result satisfies `P`. -/
def Ok (x : Except ε α) (P : α → Prop) : Prop := ∀ a, x = .ok a → P a

theorem Ok.bind {x : Except ε α} {f : α → Except ε β} {P : α → Prop} {Q : β → Prop} (first : Ok x P)
    (rest : ∀ a, P a → Ok (f a) Q) : Ok (x >>= f) Q := by
  intro b run
  cases x with
  | error e => cases run
  | ok a => exact rest a (first a rfl) b run

theorem Ok.any (x : Except ε α) : Ok x fun _ => True := fun _ _ => trivial

theorem Ok.pure {P : α → Prop} {a : α} (h : P a) : Ok (Pure.pure a : Except ε α) P := by
  intro b run
  cases run
  exact h

theorem Ok.fail {P : α → Prop} (e : ε) : Ok (throw e : Except ε α) P := fun _ run => nomatch run

theorem Ok.failBind {P : β → Prop} (e : ε) (f : α → Except ε β) : Ok ((throw e : Except ε α) >>= f) P :=
  fun _ run => nomatch run

theorem Ok.ite {c : Prop} [Decidable c] {x y : Except ε α} {P : α → Prop} (yes : c → Ok x P) (no : ¬ c → Ok y P) :
    Ok (if c then x else y) P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Ok.mapError {ε' : Type} {x : Except ε α} {f : ε → ε'} {P : α → Prop} (h : Ok x P) : Ok (x.mapError f) P := by
  intro a run
  cases x with
  | error e => cases run
  | ok b => cases run; exact h _ rfl

theorem Ok.weaken {x : Except ε α} {P Q : α → Prop} (h : Ok x P) (w : ∀ a, P a → Q a) : Ok x Q :=
  fun a run => w a (h a run)

/-- A loop keeps what each step keeps. -/
theorem Ok.forIn {P : σ → Prop} {f : α → σ → Except ε (ForInStep σ)}
    (step : ∀ a b, P b → Ok (f a b) fun r => P r.value) : ∀ (xs : List α) {init : σ}, P init → Ok (forIn xs init f) P
  | [], _, h => by rw [List.forIn_nil]; exact Ok.pure h
  | x :: rest, _, h => by
    rw [List.forIn_cons]
    refine Ok.bind (step x _ h) fun r hr => ?_
    cases r with
    | done c => exact Ok.pure hr
    | yield c => exact Ok.forIn step rest hr

/-- A loop that never stops early establishes `D` of each member, when a
later step does not undo it. -/
theorem Ok.forIn_each {P : σ → Prop} {D : α → σ → Prop} {f : α → σ → Except ε (ForInStep σ)}
    (step : ∀ a b, P b → Ok (f a b) fun r => ∃ c, r = .yield c ∧ P c ∧ D a c ∧ ∀ a', D a' b → D a' c) :
    ∀ (xs : List α) {init : σ}, P init →
      Ok (ForIn.forIn xs init f) fun out => P out ∧ (∀ a ∈ xs, D a out) ∧ ∀ a', D a' init → D a' out
  | [], _, h => by rw [List.forIn_nil]; exact Ok.pure ⟨h, by simp, fun _ d => d⟩
  | x :: rest, _, h => by
    rw [List.forIn_cons]
    refine Ok.bind (step x _ h) fun r hr => ?_
    obtain ⟨c, rfl, pc, dx, keep⟩ := hr
    refine (Ok.forIn_each step rest pc).weaken fun out ⟨po, all, later⟩ => ⟨po, ?_, fun a' d => later a' (keep a' d)⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact later _ dx
    · exact all a mem

theorem Ok.foldlM {P : σ → Prop} {f : σ → α → Except ε σ} (step : ∀ b a, P b → Ok (f b a) P) :
    ∀ (xs : List α) {init : σ}, P init → Ok (xs.foldlM f init) P
  | [], _, h => Ok.pure h
  | x :: rest, _, h => by
    rw [List.foldlM_cons]
    exact Ok.bind (step _ x h) fun _ hb => Ok.foldlM step rest hb

end MojoGrimoire.Check.StructsAccepted
