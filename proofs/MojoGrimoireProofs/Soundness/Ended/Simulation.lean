import MojoGrimoireProofs.Soundness.Execution

/-!
What two runs of the interpreter have in common, one of a program with its ends
and one of the program without them (`Sim`): the first runs out of its budget,
or the second is stuck, or both give the same, print the same and leave as many
cells. The first takes more steps and more levels of depth for its ends, never
fewer than an eighth of what the second needs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp

/-- A value that has no parts: a number, a truth value, or `None`. -/
def Flat : Value → Prop
  | .int _ | .intLit _ | .bool _ | .none => True
  | _ => False

/-- What a cell of a scalar run holds: a value with no parts, or nothing. -/
def Plain (v : Value) : Prop := v = .uninit ∨ Flat v

/-- What two runs compare of their machines. -/
structure St where
  store : Array Value
  output : Array String
  system : Option System

/-- The machine with the depth `d` left and nothing to unwind. -/
def St.at (s : St) (t : Thunk (List Name)) (d : Nat) : Machine := ⟨s.store, s.output, d, t, none, [], s.system⟩

/-- The two runs have printed the same, have as many cells, and hold only plain values. -/
structure Good (s S : St) : Prop where
  output : s.output = S.output
  system : s.system = S.system
  size : s.store.size = S.store.size
  left : ∀ (l : Nat) (v : Value), s.store[l]? = some v → Plain v
  right : ∀ (l : Nat) (v : Value), S.store[l]? = some v → Plain v

/-- An error that no part of a program catches. -/
def Hard : Signal → Prop
  | .error _ | .outside _ => True
  | _ => False

variable {α β γ δ : Type}

abbrev Post (α β : Type) := α → β → St → St → Prop

abbrev RetPost := Result → Result → St → St → Prop

inductive SimEnd (t T : Thunk (List Name)) (d D : Nat) (Q : Post α β) (R : RetPost) :
    Except Signal α × Machine → Except Signal β × Machine → Prop
  | fuel {m r} : SimEnd t T d D Q R (.error (.error .outOfFuel), m) r
  | stuck {l w M} : SimEnd t T d D Q R l (.error (.error (.stuck w)), M)
  | ok {a b s S} : Good s S → Q a b s S → SimEnd t T d D Q R (.ok a, s.at t d) (.ok b, S.at T D)
  | returned {r r' s S d' D'} : Good s S → R r r' s S →
      SimEnd t T d D Q R (.error (.returned r), s.at t d') (.error (.returned r'), S.at T D')
  | hard {e m M} : Hard e → m.output = M.output → m.system = M.system →
      SimEnd t T d D Q R (.error e, m) (.error e, M)

/-- `x` from `s` ends as `y` from `S` does, or runs out of its budget, or `y` is stuck. The depth that
`y` has is at least eight times that of `x`, and `c` more. -/
def Sim (t T : Thunk (List Name)) (c : Nat) (x : EvalM α) (y : EvalM β) (s S : St) (Q : Post α β)
    (R : RetPost := fun _ _ _ _ => False) : Prop :=
  ∀ d D, 8 * d + c ≤ D → SimEnd t T d D Q R (x.run (s.at t d)) (y.run (S.at T D))

variable {t T : Thunk (List Name)} {c : Nat} {s S : St} {Q : Post α β} {R : RetPost}

theorem Sim.more {c' : Nat} {x : EvalM α} {y : EvalM β} (h : Sim t T c x y s S Q R) (le : c ≤ c') :
    Sim t T c' x y s S Q R := fun d D hd => h d D (by omega)

theorem Sim.fuel {y : EvalM β} : Sim t T c (fail .outOfFuel : EvalM α) y s S Q R := fun _ _ _ => .fuel

theorem Sim.stuckRight {w : String} {x : EvalM α} : Sim t T c x (stuck w : EvalM β) s S Q R :=
  fun _ _ _ => .stuck

theorem Sim.pure {a : α} {b : β} (g : Good s S) (h : Q a b s S) :
    Sim t T c (pure a) (pure b) s S Q R := fun _ _ _ => .ok g h

theorem Sim.throwReturned {r r' : Result} (g : Good s S) (h : R r r' s S) :
    Sim t T c (throw (.returned r) : EvalM α) (throw (.returned r') : EvalM β) s S Q R :=
  fun _ _ _ => .returned g h

theorem Sim.throwHard {e : Signal} (g : Good s S) (h : Hard e) :
    Sim t T c (throw e : EvalM α) (throw e : EvalM β) s S Q R := fun _ _ _ => .hard h g.output g.system

theorem Sim.mono {x : EvalM α} {y : EvalM β} {Q' : Post α β} {R' : RetPost} (h : Sim t T c x y s S Q R)
    (hq : ∀ a b s' S', Good s' S' → Q a b s' S' → Q' a b s' S')
    (hr : ∀ a b s' S', Good s' S' → R a b s' S' → R' a b s' S') : Sim t T c x y s S Q' R' := by
  intro d D hd
  have := h d D hd
  generalize x.run (s.at t d) = p at this ⊢
  generalize y.run (S.at T D) = q at this ⊢
  cases this with
  | fuel => exact .fuel
  | stuck => exact .stuck
  | ok g h => exact .ok g (hq _ _ _ _ g h)
  | returned g h => exact .returned g (hr _ _ _ _ g h)
  | hard h o y => exact .hard h o y

theorem Sim.weaken {x : EvalM α} {y : EvalM β} {Q' : Post α β} (h : Sim t T c x y s S Q R)
    (hq : ∀ a b s' S', Good s' S' → Q a b s' S' → Q' a b s' S') : Sim t T c x y s S Q' R :=
  h.mono hq fun _ _ _ _ _ h => h

theorem Sim.noReturn {x : EvalM α} {y : EvalM β} (h : Sim t T c x y s S Q) : Sim t T c x y s S Q R :=
  h.mono (fun _ _ _ _ _ h => h) fun _ _ _ _ _ h => h.elim

theorem Sim.bind {x : EvalM α} {y : EvalM β} {f : α → EvalM γ} {g : β → EvalM δ} {Q' : Post γ δ}
    (h : Sim t T c x y s S Q R)
    (next : ∀ a b s' S', Good s' S' → Q a b s' S' → Sim t T c (f a) (g b) s' S' Q' R) :
    Sim t T c (x >>= f) (y >>= g) s S Q' R := by
  intro d D hd
  have := h d D hd
  rw [runReadBind, runReadBind]
  generalize x.run (s.at t d) = p at this ⊢
  generalize y.run (S.at T D) = q at this ⊢
  cases this with
  | fuel => exact .fuel
  | stuck =>
    split
    · exact .stuck
    · exact .stuck
  | ok g h => exact next _ _ _ _ g h d D hd
  | returned g h => exact .returned g h
  | hard h o y => exact .hard h o y

/-- Levels that the explicit run takes leave the other more. -/
theorem Sim.leftNested {x : EvalM α} {y : EvalM β} (k : Nat) (h : Sim t T (c + 8 * k) x y s S Q R) :
    Sim t T c (nested k x) y s S Q R := by
  intro d D hd
  rw [runReadNested]
  split
  · exact .fuel
  · rename_i enough
    have enough : ¬ d < k := enough
    have := h (d - k) D (by omega)
    rw [runReadBind]
    change SimEnd t T d D Q R (match x.run (s.at t (d - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s)) _
    generalize x.run (s.at t (d - k)) = p at this ⊢
    generalize y.run (S.at T D) = q at this ⊢
    cases this with
    | fuel => exact .fuel
    | stuck => exact .stuck
    | @ok a b s' S' g h =>
      have e : (releaseRead k a).run (s'.at t (d - k)) = (.ok a, s'.at t d) := by
        have : d - k + k = d := by omega
        change (Except.ok a, s'.at t (d - k + k)) = _
        rw [this]
      simp only [e]
      exact .ok g h
    | returned g h => exact .returned g h
    | hard h o y => exact .hard h o y

/-- The other run may take the levels that it has to spare. -/
theorem Sim.rightNested {x : EvalM α} {y : EvalM β} (k : Nat) (h : Sim t T c x y s S Q R) :
    Sim t T (c + k) x (nested k y) s S Q R := by
  intro d D hd
  rw [runReadNested]
  have enough : ¬ (S.at T D).depth < k := by change ¬ D < k; omega
  rw [ite_eq_right (by simpa using enough)]
  have := h d (D - k) (by omega)
  rw [runReadBind]
  change SimEnd t T d D Q R _ (match y.run (S.at T (D - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s))
  generalize x.run (s.at t d) = p at this ⊢
  generalize y.run (S.at T (D - k)) = q at this ⊢
  cases this with
  | fuel => exact .fuel
  | stuck => exact .stuck
  | @ok a b s' S' g h =>
    have e : (releaseRead k b).run (S'.at T (D - k)) = (.ok b, S'.at T D) := by
      have : D - k + k = D := by omega
      change (Except.ok b, S'.at T (D - k + k)) = _
      rw [this]
    simp only [e]
    exact .ok g h
  | returned g h => exact .returned g h
  | hard h o y => exact .hard h o y

/-- Both take levels. -/
theorem Sim.nested {x : EvalM α} {y : EvalM β} (k k' : Nat) (le : k' ≤ 8 * k)
    (h : Sim t T c x y s S Q R) : Sim t T c (nested k x) (nested k' y) s S Q R := by
  refine .leftNested k (.more (.rightNested k' h) (by omega))

/-- What the explicit run does alone: `x` from `s` runs out of its budget, or gives a result and a store
that meet `P`, having had at least `k` levels. -/
def Own (t : Thunk (List Name)) (k : Nat) (x : EvalM α) (s : St) (P : α → St → Prop) : Prop :=
  ∀ d, (∃ m, x.run (s.at t d) = (.error (.error .outOfFuel), m)) ∨
    ∃ a st, x.run (s.at t d) = (.ok a, ({ s with store := st } : St).at t d) ∧ k ≤ d ∧ P a { s with store := st }

/-- What the other run does alone: `y` from `S` gives `b` and leaves `S'`, given at least `k` levels. -/
def Det (T : Thunk (List Name)) (k : Nat) (y : EvalM β) (S : St) (b : β) (S' : St) : Prop :=
  ∀ D, k ≤ D → y.run (S.at T D) = (.ok b, S'.at T D)

theorem Own.pure {a : α} {P : α → St → Prop} (h : P a s) : Own t 0 (pure a) s P :=
  fun _ => .inr ⟨a, s.store, rfl, Nat.zero_le _, h⟩

theorem Own.fuel {k : Nat} {P : α → St → Prop} : Own t k (fail .outOfFuel) s P := fun _ => .inl ⟨_, rfl⟩

theorem Own.weaken {k k' : Nat} {x : EvalM α} {P P' : α → St → Prop} (h : Own t k x s P) (le : k' ≤ k)
    (imp : ∀ a s', P a s' → P' a s') : Own t k' x s P' := by
  intro d
  rcases h d with h | ⟨a, st, e, hk, h⟩
  · exact .inl h
  · exact .inr ⟨a, st, e, by omega, imp _ _ h⟩

theorem Own.bind {k k' : Nat} {x : EvalM α} {f : α → EvalM γ} {P : α → St → Prop} {P' : γ → St → Prop}
    (h : Own t k x s P)
    (next : ∀ a st, P a { s with store := st } → Own t k' (f a) { s with store := st } P') :
    Own t (max k k') (x >>= f) s P' := by
  intro d
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, hk, h⟩
  · exact .inl ⟨m, by rw [e]⟩
  · rw [e]
    rcases next a st h d with ⟨m, e⟩ | ⟨a, st, e, hk, h⟩
    · exact .inl ⟨m, e⟩
    · exact .inr ⟨a, st, e, by omega, h⟩

theorem Own.nested {k : Nat} (l : Nat) {x : EvalM α} {P : α → St → Prop} (h : Own t k x s P) :
    Own t (k + l) (nested l x) s P := by
  intro d
  rw [runReadNested]
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i enough
    have enough : ¬ d < l := enough
    rw [runReadBind]
    change (∃ m, (match x.run (s.at t (d - l)) with
      | (.ok a, s) => (releaseRead l a).run s
      | (.error e, s) => (.error e, s)) = _) ∨ ∃ a st, (match x.run (s.at t (d - l)) with
      | (.ok a, s) => (releaseRead l a).run s
      | (.error e, s) => (.error e, s)) = _ ∧ _
    rcases h (d - l) with ⟨m, e⟩ | ⟨a, st, e, hk, h⟩
    · exact .inl ⟨m, by rw [e]⟩
    · rw [e]
      refine .inr ⟨a, st, ?_, by omega, h⟩
      have : d - l + l = d := by omega
      change (Except.ok a, ({ s with store := st } : St).at t (d - l + l)) = _
      rw [this]

theorem Det.pure {b : β} {k : Nat} : Det T k (pure b) S b S := fun _ _ => rfl

theorem Det.more {k k' : Nat} {y : EvalM β} {b : β} {S' : St} (h : Det T k y S b S') (le : k ≤ k') :
    Det T k' y S b S' := fun D hD => h D (by omega)

theorem Det.bind {k : Nat} {y : EvalM β} {g : β → EvalM δ} {b : β} {e : δ} {S' S'' : St}
    (h : Det T k y S b S') (next : Det T k (g b) S' e S'') : Det T k (y >>= g) S e S'' := by
  intro D hD
  rw [runReadBind, h D hD]
  exact next D hD

theorem Det.nested {k : Nat} (l : Nat) {y : EvalM β} {b : β} {S' : St} (h : Det T k y S b S') :
    Det T (k + l) (nested l y) S b S' := by
  intro D hD
  rw [runReadNested]
  rw [ite_eq_right (by change ¬ D < l; omega), runReadBind]
  change (match y.run (S.at T (D - l)) with
      | (.ok a, s) => (releaseRead l a).run s
      | (.error e, s) => (.error e, s)) = _
  rw [h (D - l) (by omega)]
  have : D - l + l = D := by omega
  change (Except.ok b, S'.at T (D - l + l)) = _
  rw [this]

/-- What each run does alone, together. -/
theorem Sim.apart {k k' : Nat} {x : EvalM α} {y : EvalM β} {P : α → St → Prop} {b : β} {S' : St}
    (h : Own t k x s P) (h' : Det T k' y S b S') (le : k' ≤ 8 * k + c)
    (next : ∀ a st, P a { s with store := st } → Good { s with store := st } S' ∧ Q a b { s with store := st } S') :
    Sim t T c x y s S Q R := by
  intro d D hd
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, hk, h⟩
  · rw [e]; exact .fuel
  · rw [e, h' D (by omega)]
    obtain ⟨g, q⟩ := next a st h
    exact .ok g q

/-- The explicit run first does something alone. -/
theorem Sim.bindLeft {k : Nat} {x : EvalM α} {f : α → EvalM γ} {y : EvalM δ} {P : α → St → Prop}
    {Q : Post γ δ} (h : Own t k x s P)
    (next : ∀ a st, P a { s with store := st } → Sim t T c (f a) y { s with store := st } S Q R) :
    Sim t T c (x >>= f) y s S Q R := by
  intro d D hd
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, hk, h⟩
  · rw [e]; exact .fuel
  · rw [e]; exact next a st h d D hd

/-- The other run first does something alone. -/
theorem Sim.bindRight {k : Nat} {x : EvalM γ} {y : EvalM β} {g : β → EvalM δ} {b : β} {S' : St}
    {Q : Post γ δ} (h : Det T k y S b S') (le : k ≤ c) (next : Sim t T c x (g b) s S' Q R) :
    Sim t T c x (y >>= g) s S Q R := by
  intro d D hd
  rw [runReadBind, h D (by omega)]
  exact next d D hd

/-- The explicit run then does something alone. -/
theorem Sim.thenLeft {x : EvalM α} {f : α → EvalM γ} {y : EvalM β} {Q' : Post γ β}
    (h : Sim t T c x y s S Q R)
    (next : ∀ a b s' S', Good s' S' → Q a b s' S' →
      ∃ k, Own t k (f a) s' fun e s'' => Good s'' S' ∧ Q' e b s'' S') :
    Sim t T c (x >>= f) y s S Q' R := by
  have : Sim t T c (x >>= f) (y >>= Pure.pure) s S Q' R := by
    refine h.bind fun a b s' S' g q => ?_
    obtain ⟨k, own⟩ := next a b s' S' g q
    exact Sim.apart own (Det.pure (k := 0)) (by omega) fun _ _ h => h
  simpa using this

/-- A computation that reads and changes nothing of the machine: it gives a result that meets `P`, or an
error that no part of a program catches. -/
def Still (x : EvalM α) (P : α → Prop) : Prop :=
  ∃ r : Except Signal α, (∀ m, x.run m = (r, m)) ∧ (∀ e, r = .error e → Hard e) ∧ ∀ a, r = .ok a → P a

theorem Still.pure {a : α} {P : α → Prop} (h : P a) : Still (pure a : EvalM α) P :=
  ⟨.ok a, fun _ => rfl, by simp, by simpa using h⟩

theorem Still.throw {e : Signal} {P : α → Prop} (h : Hard e) : Still (throw e : EvalM α) P :=
  ⟨.error e, fun _ => rfl, by simpa using h, by simp⟩

theorem Still.fail {P : α → Prop} (e : RunError) : Still (Interp.fail e : EvalM α) P := .throw trivial

theorem Still.stuck {P : α → Prop} (w : String) : Still (Interp.stuck w : EvalM α) P := .throw trivial

theorem Still.bind {x : EvalM α} {f : α → EvalM β} {P : α → Prop} {Q : β → Prop} (h : Still x P)
    (next : ∀ a, P a → Still (f a) Q) : Still (x >>= f) Q := by
  obtain ⟨r, run, hard, ok⟩ := h
  cases r with
  | error e => exact ⟨.error e, fun m => by rw [runReadBind, run], fun e h => hard _ (by cases h; rfl), by simp⟩
  | ok a =>
    obtain ⟨r, run', rest⟩ := next a (ok a rfl)
    exact ⟨r, fun m => by rw [runReadBind, run]; exact run' m, rest⟩

/-- Both runs compute the same. -/
theorem Sim.still {x : EvalM α} {P : α → Prop} {Q : Post α α} (g : Good s S) (h : Still x P)
    (next : ∀ a, (∀ m, x.run m = (.ok a, m)) → P a → Q a a s S) : Sim t T c x x s S Q R := by
  obtain ⟨r, run, hard, meets⟩ := h
  intro d D hd
  rw [run, run]
  cases r with
  | ok a => exact .ok g (next a run (meets a rfl))
  | error e => exact .hard (hard e rfl) g.output g.system

end MojoGrimoire.Soundness.Ended
