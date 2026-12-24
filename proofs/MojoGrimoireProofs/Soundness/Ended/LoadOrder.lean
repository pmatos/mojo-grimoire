import MojoGrimoireProofs.Soundness.Ended.Loads

/-!
The interpreter reads the operands of a call in the order of their ranks, not
in that of the source. What holds of each read holds of them all.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {α β γ σ : Type} {A : Nat → Prop} {F : Prop} {t : Thunk (List Name)} {s : St}

/-- From `s`, with a depth that meets `A`, `x` gives a result and a state that meet `P`; or, if `F` allows
it, runs out of its budget. -/
def Tri (A : Nat → Prop) (F : Prop) (t : Thunk (List Name)) (x : EvalM α) (s : St) (P : α → St → Prop) : Prop :=
  ∀ d, A d → (F ∧ ∃ m, x.run (s.at t d) = (.error (.error .outOfFuel), m)) ∨
    ∃ a s', x.run (s.at t d) = (.ok a, s'.at t d) ∧ P a s'

theorem Tri.pure {a : α} {P : α → St → Prop} (h : P a s) : Tri A F t (pure a) s P := fun _ _ => .inr ⟨a, s, rfl, h⟩

theorem Tri.weaken {x : EvalM α} {P P' : α → St → Prop} (h : Tri A F t x s P) (imp : ∀ a s', P a s' → P' a s') :
    Tri A F t x s P' := fun d hd => by
  rcases h d hd with h | ⟨a, s', e, h⟩
  · exact .inl h
  · exact .inr ⟨a, s', e, imp _ _ h⟩

theorem Tri.bind {x : EvalM α} {f : α → EvalM β} {P : α → St → Prop} {P' : β → St → Prop} (h : Tri A F t x s P)
    (next : ∀ a s', P a s' → Tri A F t (f a) s' P') : Tri A F t (x >>= f) s P' := by
  intro d hd
  rw [runReadBind]
  rcases h d hd with ⟨f, m, e⟩ | ⟨a, s', e, h⟩
  · exact .inl ⟨f, m, by rw [e]⟩
  · rw [e]; exact next a s' h d hd

theorem Tri.releasing {x : EvalM α} {rel : EvalM Unit} {P : α → St → Prop} (h : Tri A F t x s P) :
    Tri A F t (releasing rel x) s P := by
  intro d hd
  unfold Interp.releasing
  rw [runReadBind]
  change (_ ∧ ∃ m, (tryCatch x _ : EvalM α).run (s.at t d) = _) ∨ ∃ a s', (tryCatch x _ : EvalM α).run (s.at t d) = _ ∧ _
  rw [runTryCatch]
  rcases h d hd with ⟨f, m, e⟩ | ⟨a, s', e, h⟩
  · exact .inl ⟨f, m, by rw [e]; rfl⟩
  · exact .inr ⟨a, s', by rw [e], h⟩

theorem Tri.forIn (Inv : List α → σ → St → Prop) {f : α → σ → EvalM (ForInStep σ)}
    (body : ∀ x xs i s, Inv (x :: xs) i s → Tri A F t (f x i) s fun r s' => ∃ i', r = .yield i' ∧ Inv xs i' s') :
    ∀ (xs : List α) (init : σ) (s : St), Inv xs init s → Tri A F t (forIn xs init f) s fun i s' => Inv [] i s'
  | [], _, _, h => .pure h
  | x :: xs, init, s, h => by
    rw [List.forIn_cons]
    refine (body x xs init s h).bind fun r s' ⟨i', e, h⟩ => ?_
    subst e
    exact Tri.forIn Inv body xs i' s' h

theorem Own.tri {x : EvalM α} {P : α → St → Prop} (h : Own t 0 x s P) :
    Tri (fun _ => True) True t x s fun a s' => P a s' ∧ ∃ st, s' = { s with store := st } := fun d _ => by
  rcases h d with h | ⟨a, st, e, -, h⟩
  · exact .inl ⟨trivial, h⟩
  · exact .inr ⟨a, _, e, h, st, rfl⟩

theorem Tri.own {x : EvalM α} {P : α → St → Prop}
    (h : Tri (fun _ => True) True t x s fun a s' => P a s' ∧ ∃ st, s' = { s with store := st }) : Own t 0 x s P := fun d => by
  rcases h d trivial with ⟨-, h⟩ | ⟨a, _, e, h, st, rfl⟩
  · exact .inl h
  · exact .inr ⟨a, st, e, Nat.zero_le _, h⟩

theorem Det.tri {k : Nat} {x : EvalM α} {a : α} {s' : St} (h : Det t k x s a s') :
    Tri (k ≤ ·) False t x s fun b s'' => b = a ∧ s'' = s' := fun d hd => .inr ⟨a, s', h d hd, rfl, rfl⟩

theorem Tri.det {k : Nat} {x : EvalM α} {a : α} {s' : St}
    (h : Tri (k ≤ ·) False t x s fun b s'' => b = a ∧ s'' = s') : Det t k x s a s' := fun d hd => by
  rcases h d hd with ⟨h, -⟩ | ⟨a, _, e, rfl, rfl⟩
  · exact h.elim
  · exact e

/-- Two lists of one length whose elements are related, each to the one in its place. -/
inductive Each (G : α → β → Prop) : List α → List β → Prop
  | nil : Each G [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : G x y → Each G xs ys → Each G (x :: xs) (y :: ys)

/-- A walk through a list that steps at the elements that `on` picks. -/
inductive Walk (Step : σ → α → σ → Prop) (on : α → Bool) : List α → σ → σ → Prop
  | nil {i : σ} : Walk Step on [] i i
  | skip {x : α} {xs : List α} {i j : σ} : on x = false → Walk Step on xs i j → Walk Step on (x :: xs) i j
  | step {x : α} {xs : List α} {i j k : σ} : on x = true → Step i x j → Walk Step on xs j k → Walk Step on (x :: xs) i k

variable {Step : σ → α → σ → Prop} {J : σ → St → Prop} {G : α → β → Prop} {load : α → EvalM β}

theorem Tri.mapM {on : α → Bool} (each : ∀ x i j s, Step i x j → J i s → Tri A F t (load x) s fun y s' => G x y ∧ J j s') :
    ∀ (xs : List α) (i j : σ) (s : St), (∀ x ∈ xs, on x = true) → Walk Step on xs i j → J i s →
      Tri A F t (xs.mapM load) s fun ys s' => Each G xs ys ∧ J j s'
  | [], _, _, _, _, .nil, h => by rw [List.mapM_nil]; exact .pure ⟨.nil, h⟩
  | x :: xs, _, _, _, all, .skip off w, h => by rw [all x (.head _)] at off; cases off
  | x :: xs, _, _, s, all, .step _ st w, h => by
    rw [List.mapM_cons]
    refine (each _ _ _ _ st h).bind fun y s' ⟨g, h⟩ => ?_
    refine (Tri.mapM each xs _ _ s' (fun x hx => all x (.tail _ hx)) w h).bind fun ys s'' ⟨gs, h⟩ => ?_
    exact .pure ⟨.cons g gs, h⟩

/-- What a pass has read: the elements that `done` picks. -/
def Read (G : α → β → Prop) (done : Nat → α → Prop) (xs : List α) (out : Array (Option β)) : Prop :=
  out.size = xs.length ∧ ∀ i x, xs[i]? = some x → (done i x → ∃ y, out[i]? = some (some y) ∧ G x y)

theorem Read.all {xs : List α} {out : Array (Option β)} (h : Read G (fun _ _ => True) xs out) :
    Each G xs (out.toList.filterMap id) := by
  obtain ⟨size', get'⟩ := h
  have get : ∀ (i : Nat) x, xs[i]? = some x → ∃ y, out.toList[i]? = some (some y) ∧ G x y := fun i x hx => by
    rw [Array.getElem?_toList]; exact get' i x hx trivial
  have size : out.toList.length = xs.length := by simpa using size'
  clear size' get'
  revert get size
  generalize out.toList = l
  intro get size
  induction xs generalizing l with
  | nil =>
    cases l with
    | nil => exact .nil
    | cons _ _ => simp at size
  | cons x xs ih =>
    cases l with
    | nil => simp at size
    | cons o l =>
      obtain ⟨y, e, g⟩ := get 0 x rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      change Each G (x :: xs) (y :: l.filterMap id)
      exact .cons g (ih l (fun i x hx => by simpa using get (i + 1) x (by simpa using hx)) (by simpa using size))

theorem Read.next {xs : List α} {out : Array (Option β)} {done done' : Nat → α → Prop} {i : Nat} {x : α} {y : β}
    (h : Read G done xs out) (at_ : xs[i]? = some x) (g : G x y) (imp : ∀ j z, j ≠ i → done' j z → done j z) :
    Read G done' xs (out.set! i (some y)) := by
  obtain ⟨size, get⟩ := h
  refine ⟨by simpa using size, fun j z hz d => ?_⟩
  by_cases e : j = i
  · subst e
    rw [at_] at hz; cases hz
    have : j < out.size := by rw [size]; exact (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨y, by simp [this], g⟩
  · obtain ⟨y, e', g⟩ := get j z hz (imp j z e d)
    exact ⟨y, by simp [Ne.symm e, e'], g⟩

theorem Read.imp {xs : List α} {out : Array (Option β)} {done done' : Nat → α → Prop}
    (h : Read G done xs out) (imp : ∀ i x, xs[i]? = some x → done' i x → done i x) : Read G done' xs out :=
  ⟨h.1, fun i x hx d => h.2 i x hx (imp i x hx d)⟩

/-- What `loadOrRelease` keeps: the values read, what was staged, and what was made. -/
abbrev Loading (α β : Type) := Array (Option β) × Array (Option α) × List (α × β)

/-- One pass, that of the rank `r`, over elements none of which is staged. -/
theorem Tri.pass {rank : α → Nat} {xs : List α} {r : Nat} {f : α × Nat → Loading α β → EvalM (ForInStep (Loading α β))}
    (each : ∀ x i j s, Step i x j → J i s → Tri A F t (load x) s fun y s' => G x y ∧ J j s')
    (on : ∀ x ∈ xs, rank x = r → ∀ n (st : Loading α β), st.2.1 = xs.toArray.map (fun _ => none) →
      ∀ s P, Tri A F t (load x) s P → Tri A F t (f (x, n) st) s fun z s' =>
        ∃ y made, z = .yield (st.1.set! n (some y), st.2.1, made) ∧ P y s')
    (off : ∀ x ∈ xs, rank x ≠ r → ∀ n (st : Loading α β), st.2.1 = xs.toArray.map (fun _ => none) →
      f (x, n) st = Pure.pure (.yield st)) {i j : σ} (walk : Walk Step (rank · == r) xs i j) {st : Loading α β}
    (none : st.2.1 = xs.toArray.map (fun _ => none)) (read : Read G (fun _ x => rank x < r) xs st.1) (start : J i s) :
    Tri A F t (ForIn.forIn xs.zipIdx st f) s fun st s' =>
      st.2.1 = xs.toArray.map (fun _ => Option.none) ∧ Read G (fun _ x => rank x < r + 1) xs st.1 ∧ J j s' := by
  let Inv (ps : List (α × Nat)) (st : Loading α β) (s : St) : Prop := ∃ n i, ps = (xs.drop n).zipIdx n ∧
    st.2.1 = xs.toArray.map (fun _ => Option.none) ∧
    Read G (fun m x => rank x < r ∨ rank x = r ∧ m < n) xs st.1 ∧ Walk Step (rank · == r) (xs.drop n) i j ∧ J i s
  refine (Tri.forIn Inv ?_ xs.zipIdx st s ⟨0, i, by simp, none, ?_, by simpa using walk, start⟩).weaken ?_
  · rintro ⟨x, m⟩ ps st s ⟨n, i, eq, none, read, walk, start⟩
    cases hd : xs.drop n with
    | nil => rw [hd] at eq; simp at eq
    | cons x' rest =>
      rw [hd, List.zipIdx_cons] at eq
      simp only [List.cons.injEq, Prod.mk.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
      have next : xs.drop (m + 1) = rest := by rw [← List.drop_drop, hd]; rfl
      have at_ : xs[m]? = some x := by
        have := congrArg (·[0]?) hd
        simpa using this
      have mem : x ∈ xs := List.mem_of_getElem? at_
      rw [hd] at walk
      cases walk with
      | skip no walk =>
        have no : rank x ≠ r := by simpa using no
        rw [off x mem no m st none]
        refine .pure ⟨st, rfl, m + 1, i, by rw [next], none, read.imp ?_, by rwa [next], start⟩
        intro l z hz d
        rcases d with d | ⟨d, lt⟩
        · exact .inl d
        · by_cases e : l = m
          · subst e; rw [at_] at hz; cases hz; exact (no d).elim
          · exact .inr ⟨d, by omega⟩
      | @step _ _ _ i' _ yes st' walk =>
        refine (on x mem (by simpa using yes) m st none s _ (each x i i' s st' start)).weaken ?_
        rintro _ s' ⟨y, made, rfl, g, start⟩
        refine ⟨_, rfl, m + 1, i', by rw [next], none, read.next at_ g ?_, by rwa [next], start⟩
        intro l z ne d
        rcases d with d | ⟨d, lt⟩
        · exact .inl d
        · exact .inr ⟨d, by omega⟩
  · exact read.imp fun m x _ d => by
      rcases d with d | ⟨_, d⟩
      · exact d
      · omega
  · rintro st s ⟨n, i, eq, none, read, walk, start⟩
    have over : xs.drop n = [] := by
      cases hd : xs.drop n with
      | nil => rfl
      | cons _ _ => rw [hd] at eq; simp at eq
    rw [over] at walk
    cases walk
    refine ⟨none, read.imp fun m x hx d => ?_, start⟩
    have : m < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    have : xs.length ≤ n := by simpa using over
    by_cases e : rank x = r
    · exact .inr ⟨e, by omega⟩
    · exact .inl (by omega)

/-- Reading elements of the first two ranks, none of which is staged: those of the first in order, then those of
the second. -/
theorem Tri.loadOrRelease {rank : α → Nat} {dl : α → β → EvalM Unit} {dp : α → EvalM Unit} {xs : List α}
    {stage : α → EvalM (Option α)}
    (each : ∀ x i j s, Step i x j → J i s → Tri A F t (load x) s fun y s' => G x y ∧ J j s')
    (ranks : ∀ x ∈ xs, rank x = 1 ∨ rank x = 2) (now : ∀ x ∈ xs, rank x = 1 → stage x = Pure.pure none) {i j k : σ}
    (first : Walk Step (rank · == 1) xs i j) (second : Walk Step (rank · == 2) xs j k) (start : J i s) :
    Tri A F t (loadOrRelease rank load dl dp xs [] stage) s fun ys s' => Each G xs ys ∧ J k s' := by
  have third : Walk Step (rank · == 3) xs k k := by
    clear first second start now each
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      refine .skip ?_ (ih fun x hx => ranks x (.tail _ hx))
      rcases ranks x (.head _) with e | e <;> simp [e]
  unfold Interp.loadOrRelease
  have order : inTurn [] xs.zipIdx = xs.zipIdx := rfl
  simp only [order, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine (Tri.pass each ?_ ?_ first (by rfl) ⟨by simp, fun m x hx lt => ?_⟩ start).bind ?_
  · intro x hx e n st none s P h
    simp only [e, now x hx e, beq_self_eq_true, Bool.and_self, ite_true]
    refine (Tri.releasing (.pure (P := fun a s' => a = Option.none ∧ s' = s) ⟨rfl, rfl⟩)).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact h.releasing.bind fun y s' p => .pure ⟨y, _, rfl, p⟩
  · intro x hx e n st none
    have e : (rank x == 1) = false := by simpa using e
    simp [e]
  · rcases ranks x (List.mem_of_getElem? hx) with e | e <;> omega
  rintro st s ⟨none, read, start⟩
  refine (Tri.pass each ?_ ?_ second none read start).bind ?_
  · intro x hx e n st none s P h
    simp only [e, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
    exact h.releasing.bind fun y s' p => .pure ⟨y, _, rfl, p⟩
  · intro x hx e n st none
    have e : (rank x == 2) = false := by simpa using e
    obtain ⟨o, g, made⟩ := st
    have none : g = _ := none
    subst none
    have : ((xs.toArray.map fun _ => (Option.none : Option α))[n]?).bind id = Option.none := by
      rw [Array.getElem?_map]; cases xs.toArray[n]? <;> rfl
    simp only [e, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true, this]
  rintro st s ⟨none, read, start⟩
  refine (Tri.pass each ?_ ?_ third none read start).bind ?_
  · intro x hx e n st none s P h
    rcases ranks x hx with e' | e' <;> omega
  · intro x hx e n st none
    have e : (rank x == 3) = false := by simpa using e
    simp [e]
  rintro st s ⟨none, read, start⟩
  exact .pure ⟨(read.imp fun m x hx _ => by rcases ranks x (List.mem_of_getElem? hx) with e | e <;> omega).all, start⟩

end MojoGrimoire.Soundness.Ended
