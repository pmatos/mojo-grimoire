import MojoGrimoireProofs.Soundness.Ended.Memory

/-!
What two runs of the interpreter have in common, one of a program with its ends
and one of the program without them (`Sim`), with whatever budget it needs: the
first runs out of its budget, or the second is stuck, or both give the same,
print the same and leave as many cells.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp

/-- What the book of addresses holds in a run that asks for none: no memory has an address, all of it may be written,
and none is an array. -/
structure Unaddressed (book : AddressBook) : Prop where
  entries : book.entries = #[]
  readOnly : book.readOnly = []
  arrays : ∀ (l : Nat) (u : Ty) (n : Nat), book.arrays[l]? ≠ some (.array u n)

/-- What two runs compare of their machines, and what the interpreter keeps beside. -/
structure St where
  store : Array Value
  output : Array String
  system : Option System
  book : AddressBook
  quiet : Unaddressed book

/-- The machine with the depth `d` left and nothing to unwind. -/
def St.at (s : St) (t : Thunk (List Name)) (d : Nat) : Machine := ⟨s.store, s.output, d, t, none, [], s.system, s.book⟩

/-- The two runs have printed the same, have as many cells, and hold only plain values and structs. -/
structure Good (s S : St) : Prop where
  output : s.output = S.output
  system : s.system = S.system
  size : s.store.size = S.store.size
  left : ∀ (l : Nat) (v : Value), s.store[l]? = some v → isStruct v = false → Plain v
  right : ∀ (l : Nat) (v : Value), S.store[l]? = some v → isStruct v = false → Plain v

/-- An error that no part of a program catches. -/
def Hard : Signal → Prop
  | .error _ | .outside _ => True
  | _ => False

variable {α β γ δ : Type}

abbrev Post (α β : Type) := α → β → St → St → Prop

abbrev RetPost := Result → Result → St → St → Prop

/-- How the explicit run, with the depth `d`, and the other end. The other run is a function of its fuel and
of its depth: what it gives is the same for all that are at least `K`. -/
inductive SimEnd (t T : Thunk (List Name)) (d : Nat) (Q : Post α β) (R : RetPost) (K : Nat) (y : Nat → EvalM β) (S₀ : St) :
    Except Signal α × Machine → Prop
  | fuel {m} : SimEnd t T d Q R K y S₀ (.error (.error .outOfFuel), m)
  | stuck {l} : (∀ N D, K ≤ N → K ≤ D → ∃ w M, (y N).run (S₀.at T D) = (.error (.error (.stuck w)), M)) →
      SimEnd t T d Q R K y S₀ l
  | ok {a b s S} : Good s S → Q a b s S → (∀ N D, K ≤ N → K ≤ D → (y N).run (S₀.at T D) = (.ok b, S.at T D)) →
      SimEnd t T d Q R K y S₀ (.ok a, s.at t d)
  | returned {v w s S d'} : Good s S → R v w s S →
      (∀ N D, K ≤ N → K ≤ D → ∃ D', (y N).run (S₀.at T D) = (.error (.returned w), S.at T D')) →
      SimEnd t T d Q R K y S₀ (.error (.returned v), s.at t d')
  | hard {e m} : Hard e → (∀ N D, K ≤ N → K ≤ D →
      ∃ M, (y N).run (S₀.at T D) = (.error e, M) ∧ m.output = M.output ∧ m.system = M.system) → SimEnd t T d Q R K y S₀ (.error e, m)

/-- `x` from `s` ends as `y` from `S` does once its fuel and its depth are large enough, or runs out of its
budget, or `y` is stuck. -/
def Sim (t T : Thunk (List Name)) (x : EvalM α) (y : Nat → EvalM β) (s S : St) (Q : Post α β)
    (R : RetPost := fun _ _ _ _ => False) : Prop :=
  ∀ d, ∃ K, SimEnd t T d Q R K y S (x.run (s.at t d))

variable {t T : Thunk (List Name)} {s S : St} {Q : Post α β} {R : RetPost}

theorem Sim.fuel {y : Nat → EvalM β} : Sim t T (fail .outOfFuel : EvalM α) y s S Q R := fun _ => ⟨0, .fuel⟩

theorem Sim.stuckRight {w : String} {x : EvalM α} : Sim t T x (fun _ => (stuck w : EvalM β)) s S Q R :=
  fun _ => ⟨0, .stuck fun _ _ _ _ => ⟨_, _, rfl⟩⟩

theorem Sim.pure {a : α} {b : β} (g : Good s S) (h : Q a b s S) :
    Sim t T (pure a) (fun _ => pure b) s S Q R := fun _ => ⟨0, .ok g h fun _ _ _ _ => rfl⟩

theorem Sim.throwReturned {v w : Result} (g : Good s S) (h : R v w s S) :
    Sim t T (throw (.returned v) : EvalM α) (fun _ => (throw (.returned w) : EvalM β)) s S Q R :=
  fun _ => ⟨0, .returned g h fun _ _ _ _ => ⟨_, rfl⟩⟩

theorem Sim.throwHard {e : Signal} (g : Good s S) (h : Hard e) :
    Sim t T (throw e : EvalM α) (fun _ => (throw e : EvalM β)) s S Q R :=
  fun _ => ⟨0, .hard h fun _ _ _ _ => ⟨_, rfl, g.output, g.system⟩⟩

/-- Another computation that runs as `y` does. -/
theorem SimEnd.via {d K K' : Nat} {y : Nat → EvalM β} {y' : Nat → EvalM β} {S' : St} {p : Except Signal α × Machine}
    (h : SimEnd t T d Q R K y S p)
    (run : ∀ N D, K' ≤ N → K' ≤ D → ∃ N', K ≤ N' ∧ K ≤ D ∧ (y' N).run (S'.at T D) = (y N').run (S.at T D)) :
    SimEnd t T d Q R K' y' S' p := by
  cases h with
  | fuel => exact .fuel
  | stuck h => exact .stuck fun N D hN hD => by obtain ⟨N', l, l', e⟩ := run N D hN hD; rw [e]; exact h N' D l l'
  | ok g q h => exact .ok g q fun N D hN hD => by obtain ⟨N', l, l', e⟩ := run N D hN hD; rw [e]; exact h N' D l l'
  | returned g q h => exact .returned g q fun N D hN hD => by obtain ⟨N', l, l', e⟩ := run N D hN hD; rw [e]; exact h N' D l l'
  | hard k h => exact .hard k fun N D hN hD => by obtain ⟨N', l, l', e⟩ := run N D hN hD; rw [e]; exact h N' D l l'

/-- The other run may have a unit of fuel more. -/
theorem Sim.succ {x : EvalM α} {y : Nat → EvalM β} (h : Sim t T x (fun N => y (N + 1)) s S Q R) : Sim t T x y s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h d
  refine ⟨K + 1, h.via fun N D hN hD => ⟨N - 1, by omega, by omega, ?_⟩⟩
  rw [Nat.sub_add_cancel (by omega)]

/-- What holds of large fuel holds with a unit more. -/
theorem Sim.up {x : EvalM α} {y : Nat → EvalM β} (h : Sim t T x y s S Q R) : Sim t T x (fun N => y (N + 1)) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h d
  exact ⟨K, h.via fun N D hN hD => ⟨N + 1, by omega, hD, rfl⟩⟩

theorem Sim.mono {x : EvalM α} {y : Nat → EvalM β} {Q' : Post α β} {R' : RetPost} (h : Sim t T x y s S Q R)
    (hq : ∀ a b s' S', Good s' S' → Q a b s' S' → Q' a b s' S')
    (hr : ∀ a b s' S', Good s' S' → R a b s' S' → R' a b s' S') : Sim t T x y s S Q' R' := by
  intro d
  obtain ⟨K, h⟩ := h d
  refine ⟨K, ?_⟩
  generalize x.run (s.at t d) = p at h ⊢
  cases h with
  | fuel => exact .fuel
  | stuck h => exact .stuck h
  | ok g q h => exact .ok g (hq _ _ _ _ g q) h
  | returned g q h => exact .returned g (hr _ _ _ _ g q) h
  | hard e h => exact .hard e h

theorem Sim.weaken {x : EvalM α} {y : Nat → EvalM β} {Q' : Post α β} (h : Sim t T x y s S Q R)
    (hq : ∀ a b s' S', Good s' S' → Q a b s' S' → Q' a b s' S') : Sim t T x y s S Q' R :=
  h.mono hq fun _ _ _ _ _ h => h

theorem Sim.noReturn {x : EvalM α} {y : Nat → EvalM β} (h : Sim t T x y s S Q) : Sim t T x y s S Q R :=
  h.mono (fun _ _ _ _ _ h => h) fun _ _ _ _ _ h => h.elim

theorem Sim.bind {x : EvalM α} {y : Nat → EvalM β} {f : α → EvalM γ} {g : Nat → β → EvalM δ} {Q' : Post γ δ}
    (h : Sim t T x y s S Q R)
    (next : ∀ a b s' S', Good s' S' → Q a b s' S' → Sim t T (f a) (fun N => g N b) s' S' Q' R) :
    Sim t T (x >>= f) (fun N => y N >>= g N) s S Q' R := by
  intro d
  obtain ⟨K, h⟩ := h d
  rw [runReadBind]
  generalize x.run (s.at t d) = p at h ⊢
  cases h with
  | fuel => exact ⟨K, .fuel⟩
  | stuck h =>
    refine ⟨K, .stuck fun N D hN hD => ?_⟩
    obtain ⟨w, M, e⟩ := h N D hN hD
    exact ⟨w, M, by rw [runReadBind, e]⟩
  | ok good q h =>
    obtain ⟨K', h'⟩ := next _ _ _ _ good q d
    refine ⟨max K K', h'.via fun N D hN hD => ⟨N, by omega, by omega, ?_⟩⟩
    rw [runReadBind, h N D (by omega) (by omega)]
  | returned g q h =>
    refine ⟨K, .returned g q fun N D hN hD => ?_⟩
    obtain ⟨D', e⟩ := h N D hN hD
    exact ⟨D', by rw [runReadBind, e]⟩
  | hard e h =>
    refine ⟨K, .hard e fun N D hN hD => ?_⟩
    obtain ⟨M, e, rest⟩ := h N D hN hD
    exact ⟨M, by rw [runReadBind, e], rest⟩

theorem Sim.leftNested {x : EvalM α} {y : Nat → EvalM β} (k : Nat) (h : Sim t T x y s S Q R) :
    Sim t T (nested k x) y s S Q R := by
  intro d
  rw [runReadNested]
  split
  · exact ⟨0, .fuel⟩
  · rename_i enough
    have enough : ¬ d < k := enough
    obtain ⟨K, h⟩ := h (d - k)
    refine ⟨K, ?_⟩
    rw [runReadBind]
    change SimEnd t T d Q R K y S (match x.run (s.at t (d - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s))
    generalize x.run (s.at t (d - k)) = p at h ⊢
    cases h with
    | fuel => exact .fuel
    | stuck h => exact .stuck h
    | @ok a b s' S' g q h =>
      have e : (releaseRead k a).run (s'.at t (d - k)) = (.ok a, s'.at t d) := by
        have : d - k + k = d := by omega
        change (Except.ok a, s'.at t (d - k + k)) = _
        rw [this]
      simp only [e]
      exact .ok g q h
    | returned g q h => exact .returned g q h
    | hard e h => exact .hard e h

/-- What a computation does with `k` levels less. -/
theorem run_nested {y : EvalM β} {k D : Nat} (enough : k ≤ D) : (nested k y).run (S.at T D) =
    match y.run (S.at T (D - k)) with
      | (.ok a, s) => (.ok a, { s with depth := s.depth + k })
      | (.error e, s) => (.error e, s) := by
  rw [runReadNested, ite_eq_right (by change ¬ D < k; omega), runReadBind]
  change (match y.run (S.at T (D - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s)) = _
  generalize y.run (S.at T (D - k)) = p
  obtain ⟨r, M⟩ := p
  cases r <;> rfl

theorem Sim.rightNested {x : EvalM α} {y : Nat → EvalM β} (k : Nat) (h : Sim t T x y s S Q R) :
    Sim t T x (fun N => nested k (y N)) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h d
  refine ⟨K + k, ?_⟩
  generalize x.run (s.at t d) = p at h ⊢
  cases h with
  | fuel => exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N (D - k) (by omega) (by omega)
    exact ⟨w, M, by rw [run_nested (by omega), e]⟩
  | @ok a b s' S' g q h =>
    refine .ok g q fun N D hN hD => ?_
    rw [run_nested (by omega), h N (D - k) (by omega) (by omega)]
    change (Except.ok b, S'.at T (D - k + k)) = _
    rw [Nat.sub_add_cancel (by omega)]
  | returned g q h =>
    refine .returned g q fun N D hN hD => ?_
    obtain ⟨D', e⟩ := h N (D - k) (by omega) (by omega)
    exact ⟨D', by rw [run_nested (by omega), e]⟩
  | hard e h =>
    refine .hard e fun N D hN hD => ?_
    obtain ⟨M, e, rest⟩ := h N (D - k) (by omega) (by omega)
    exact ⟨M, by rw [run_nested (by omega), e], rest⟩

/-- Both take levels. -/
theorem Sim.nested {x : EvalM α} {y : Nat → EvalM β} (k k' : Nat) (h : Sim t T x y s S Q R) :
    Sim t T (nested k x) (fun N => nested k' (y N)) s S Q R := .leftNested k (.rightNested k' h)

/-- What the explicit run does alone: `x` from `s` runs out of its budget, or gives a result and a store
that meet `P`. -/
def Own (t : Thunk (List Name)) (x : EvalM α) (s : St) (P : α → St → Prop) : Prop :=
  ∀ d, (∃ m, x.run (s.at t d) = (.error (.error .outOfFuel), m)) ∨
    ∃ a st, x.run (s.at t d) = (.ok a, ({ s with store := st } : St).at t d) ∧ P a { s with store := st }

/-- What a computation does with any depth: `x` from `s` gives `a` and leaves `s'`. -/
def Sure (t : Thunk (List Name)) (x : EvalM α) (s : St) (a : α) (s' : St) : Prop :=
  ∀ d, x.run (s.at t d) = (.ok a, s'.at t d)

/-- What the other run does alone: `y` from `S` gives `b` and leaves `S'`, once its fuel and its depth are
large enough. -/
def Det (T : Thunk (List Name)) (y : Nat → EvalM β) (S : St) (b : β) (S' : St) : Prop :=
  ∃ K, ∀ N D, K ≤ N → K ≤ D → (y N).run (S.at T D) = (.ok b, S'.at T D)

theorem Own.pure {a : α} {P : α → St → Prop} (h : P a s) : Own t (pure a) s P := fun _ => .inr ⟨a, s.store, rfl, h⟩

theorem Own.fuel {P : α → St → Prop} : Own t (fail .outOfFuel) s P := fun _ => .inl ⟨_, rfl⟩

theorem Own.weaken {x : EvalM α} {P P' : α → St → Prop} (h : Own t x s P) (imp : ∀ a s', P a s' → P' a s') : Own t x s P' := by
  intro d
  rcases h d with h | ⟨a, st, e, h⟩
  · exact .inl h
  · exact .inr ⟨a, st, e, imp _ _ h⟩

/-- One computation after another. -/
theorem Own.and {x : EvalM α} {f : α → EvalM γ} {P : α → St → Prop} {P' : γ → St → Prop} (h : Own t x s P)
    (next : ∀ a st, P a { s with store := st } → Own t (f a) { s with store := st } P') : Own t (x >>= f) s P' := by
  intro d
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, h⟩
  · exact .inl ⟨m, by rw [e]⟩
  · rw [e]; exact next a st h d

theorem Own.nested (l : Nat) {x : EvalM α} {P : α → St → Prop} (h : Own t x s P) : Own t (nested l x) s P := by
  intro d
  by_cases enough : l ≤ d
  · rw [run_nested enough]
    rcases h (d - l) with ⟨m, e⟩ | ⟨a, st, e, h⟩
    · exact .inl ⟨m, by rw [e]⟩
    · rw [e]
      refine .inr ⟨a, st, ?_, h⟩
      change (Except.ok a, ({ s with store := st } : St).at t (d - l + l)) = _
      rw [Nat.sub_add_cancel enough]
  · rw [runReadNested, ite_eq_left (by change d < l; omega)]
    exact .inl ⟨_, rfl⟩

theorem Sure.pure {a : α} : Sure t (pure a) s a s := fun _ => rfl

/-- A step of the machine, as a part of a run. -/
theorem Sure.ofStep {x : StepM α} {a : α} {s' : St} (h : ∀ d, x.run (s.at t d) = (.ok a, s'.at t d)) :
    Sure t (liftM x) s a s' := fun d => (runLift x _).trans (h d)

/-- A step that a run is known to do. -/
theorem Sure.step {x : StepM α} {a : α} {s' : St} (h : Sure t (liftM x) s a s') (d : Nat) :
    x.run (s.at t d) = (.ok a, s'.at t d) := (runLift x _).symm.trans (h d)

theorem Sure.bind {x : EvalM α} {f : α → EvalM γ} {a : α} {b : γ} {s' s'' : St} (h : Sure t x s a s')
    (next : Sure t (f a) s' b s'') : Sure t (x >>= f) s b s'' := fun d => by rw [runReadBind, h d]; exact next d

theorem Sure.own {x : EvalM α} {a : α} {st : Array Value} (h : Sure t x s a { s with store := st }) :
    Own t x s fun b s' => b = a ∧ s' = { s with store := st } := fun d => .inr ⟨a, st, h d, rfl, rfl⟩

theorem Sure.det {y : EvalM β} {b : β} {S' : St} (h : Sure T y S b S') : Det T (fun _ => y) S b S' := ⟨0, fun _ D _ _ => h D⟩

theorem Det.pure {b : β} : Det T (fun _ => pure b) S b S := Sure.pure.det

theorem Det.succ {y : Nat → EvalM β} {b : β} {S' : St} (h : Det T (fun N => y (N + 1)) S b S') : Det T y S b S' := by
  obtain ⟨K, h⟩ := h
  refine ⟨K + 1, fun N D hN hD => ?_⟩
  rw [← h (N - 1) D (by omega) (by omega)]
  simp only [Nat.sub_add_cancel (show 1 ≤ N by omega)]

theorem Det.up {y : Nat → EvalM β} {b : β} {S' : St} (h : Det T y S b S') : Det T (fun N => y (N + 1)) S b S' := by
  obtain ⟨K, h⟩ := h
  exact ⟨K, fun N D hN hD => h (N + 1) D (by omega) hD⟩

theorem Det.bind {y : Nat → EvalM β} {g : Nat → β → EvalM δ} {b : β} {e : δ} {S' S'' : St} (h : Det T y S b S')
    (next : Det T (fun N => g N b) S' e S'') : Det T (fun N => y N >>= g N) S e S'' := by
  obtain ⟨K, h⟩ := h
  obtain ⟨K', h'⟩ := next
  exact ⟨max K K', fun N D hN hD => by rw [runReadBind, h N D (by omega) (by omega)]; exact h' N D (by omega) (by omega)⟩

theorem Det.nested (l : Nat) {y : Nat → EvalM β} {b : β} {S' : St} (h : Det T y S b S') :
    Det T (fun N => nested l (y N)) S b S' := by
  obtain ⟨K, h⟩ := h
  refine ⟨K + l, fun N D hN hD => ?_⟩
  rw [run_nested (by omega), h N (D - l) (by omega) (by omega)]
  change (Except.ok b, S'.at T (D - l + l)) = _
  rw [Nat.sub_add_cancel (by omega)]

/-- What each run does alone, together. -/
theorem Sim.apart {x : EvalM α} {y : Nat → EvalM β} {P : α → St → Prop} {b : β} {S' : St}
    (h : Own t x s P) (h' : Det T y S b S')
    (next : ∀ a st, P a { s with store := st } → Good { s with store := st } S' ∧ Q a b { s with store := st } S') :
    Sim t T x y s S Q R := by
  intro d
  obtain ⟨K, h'⟩ := h'
  refine ⟨K, ?_⟩
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, h⟩
  · rw [e]; exact .fuel
  · rw [e]
    obtain ⟨g, q⟩ := next a st h
    exact .ok g q h'

/-- The explicit run first does something alone. -/
theorem Sim.bindLeft {x : EvalM α} {f : α → EvalM γ} {y : Nat → EvalM δ} {P : α → St → Prop}
    {Q : Post γ δ} (h : Own t x s P)
    (next : ∀ a st, P a { s with store := st } → Sim t T (f a) y { s with store := st } S Q R) :
    Sim t T (x >>= f) y s S Q R := by
  intro d
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | ⟨a, st, e, h⟩
  · rw [e]; exact ⟨0, .fuel⟩
  · rw [e]; exact next a st h d

/-- The explicit run first does something alone, which it is known to end. -/
theorem Sim.sureLeft {x : EvalM α} {f : α → EvalM γ} {y : Nat → EvalM δ} {a : α} {s' : St} {Q : Post γ δ} (h : Sure t x s a s')
    (next : Sim t T (f a) y s' S Q R) : Sim t T (x >>= f) y s S Q R := by
  intro d
  rw [runReadBind, h d]
  exact next d

/-- The other run first does something alone. -/
theorem Sim.bindRight {x : EvalM γ} {y : Nat → EvalM β} {g : Nat → β → EvalM δ} {b : β} {S' : St}
    {Q : Post γ δ} (h : Det T y S b S') (next : Sim t T x (fun N => g N b) s S' Q R) :
    Sim t T x (fun N => y N >>= g N) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h
  obtain ⟨K', h'⟩ := next d
  refine ⟨max K K', h'.via fun N D hN hD => ⟨N, by omega, by omega, ?_⟩⟩
  rw [runReadBind, h N D (by omega) (by omega)]

/-- The explicit run then does something alone. -/
theorem Sim.thenLeft {x : EvalM α} {f : α → EvalM γ} {y : Nat → EvalM β} {Q' : Post γ β}
    (h : Sim t T x y s S Q R)
    (next : ∀ a b s' S', Good s' S' → Q a b s' S' → Own t (f a) s' fun e s'' => Good s'' S' ∧ Q' e b s'' S') :
    Sim t T (x >>= f) y s S Q' R := by
  have : Sim t T (x >>= f) (fun N => y N >>= Pure.pure) s S Q' R :=
    h.bind fun a b s' S' g q => Sim.apart (next a b s' S' g q) Det.pure fun _ _ h => h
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
    (next : ∀ a, (∀ m, x.run m = (.ok a, m)) → P a → Q a a s S) : Sim t T x (fun _ => x) s S Q R := by
  obtain ⟨r, run, hard, meets⟩ := h
  intro d
  refine ⟨0, ?_⟩
  rw [run]
  cases r with
  | ok a => exact .ok g (next a run (meets a rfl)) fun _ _ _ _ => run _
  | error e => exact .hard (hard e rfl) fun _ _ _ _ => ⟨_, run _, g.output, g.system⟩

end MojoGrimoire.Soundness.Ended
