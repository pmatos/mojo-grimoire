import MojoGrimoireProofs.Soundness.Ended.Values

/-!
The ends that the explicit run has alone, and the operands that both runs read
late, once every operand is evaluated.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program}

/-- The explicit store after ends alone: some cells hold nothing any more. -/
structure Fewer (h h' : Held) (env : Env) (S s s' : Array Value) : Prop where
  scope : Scope s' S h' env
  less : ∀ l ∈ held h' env, l ∈ held h env
  size : s'.size = s.size
  cells : ∀ l : Nat, s'[l]? = s[l]? ∨ s'[l]? = some .uninit
  rest : ∀ l, l ∉ held h env → s'[l]? = s[l]?

theorem Fewer.refl {S s : Array Value} (sc : Scope s S h env) : Fewer h h env S s s :=
  ⟨sc, fun _ h => h, rfl, fun _ => .inl rfl, fun _ _ => rfl⟩

theorem Fewer.trans {S s s' s'' : Array Value} (a : Fewer h h' env S s s') (b : Fewer h' h'' env S s' s'') :
    Fewer h h'' env S s s'' where
  scope := b.scope
  less l hl := a.less l (b.less l hl)
  size := b.size.trans a.size
  cells l := by
    rcases b.cells l with e | e
    · rw [e]; exact a.cells l
    · exact .inr e
  rest l hl := (b.rest l fun h => hl (a.less l h)).trans (a.rest l hl)

theorem Fewer.good {s' : St} (a : Fewer h h' env S.store s.store s'.store) (g : Good s S)
    (o : s'.output = s.output) (y : s'.system = s.system) : Good s' S where
  output := o.trans g.output
  system := y.trans g.system
  size := a.size.trans g.size
  left l v hv := by
    rcases a.cells l with e | e
    · exact g.left l v (e ▸ hv)
    · rw [e] at hv; cases hv; exact .inl rfl
  right := g.right

theorem ownPlaceRef {b : Binding} {x : Name} (k : env.lookup x = some b) (n : Nat) :
    Own t 0 (placeRef prog n env (.var x)) s fun r s' => r = b.ref ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [placeRef, placePart, lookupVar, k]
    exact (Own.nested 1 (P := fun r s' => r = b.ref ∧ s' = s) (.pure ⟨rfl, rfl⟩)).weaken (by omega) fun _ _ h => h

theorem detPlaceRef {b : Binding} {x : Name} (k : env.lookup x = some b) {n : Nat} (hn : 1 ≤ n) :
    Det T 1 (placeRef prog n env (.var x)) S b.ref S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [placeRef, placePart, lookupVar, k]
  exact Det.nested 1 (Det.pure (k := 0))

theorem ownPlaceResult {b : Binding} {x : Name} (k : env.lookup x = some b) (n : Nat) :
    Own t 0 (placeResult prog n env (.var x)) s fun r s' => r = .ref b.ref ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [placeResult, placePart, lookupVar, k]
    exact (Own.nested 1 (P := fun r s' => r = .ref b.ref ∧ s' = s) (.pure ⟨rfl, rfl⟩)).weaken (by omega) fun _ _ h => h

theorem detPlaceResult {b : Binding} {x : Name} (k : env.lookup x = some b) {n : Nat} (hn : 1 ≤ n) :
    Det T 1 (placeResult prog n env (.var x)) S (.ref b.ref) S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [placeResult, placePart, lookupVar, k]
  exact Det.nested 1 (Det.pure (k := 0))

theorem read_some {x : Name} (k : Ended.read x h = some h') : h' = h ∧ h.lookup x = some true := by
  unfold Ended.read at k; split at k
  · cases k; exact ⟨rfl, by simp_all⟩
  · cases k

/-- One end of the check. -/
theorem fewer_clear {x : Name} {b : Binding} {st : Array Value} (sc : Scope s.store S.store h env)
    (k : env.lookup x = some b) (hx : x ≠ "$frame") (c : Cleared s.store st b.ref.loc) (cell : b.ref.loc < s.store.size)
    (old : b.ref.loc ∈ held h env ∨ s.store[b.ref.loc]? = some .uninit) :
    Fewer h (Ended.set x false h) env S.store s.store st := by
  obtain ⟨sc', mem⟩ := sc.set k hx (s' := st) (S' := S.store) false c.size (by simp) fun l ne hl => by
    obtain ⟨v, f, a, b⟩ := sc.same l hl
    exact ⟨v, f, by rw [c.rest l ne]; exact a, b⟩
  have gone : st[b.ref.loc]? = some .uninit := by
    obtain ⟨v, hv⟩ : ∃ v, s.store[b.ref.loc]? = some v := ⟨_, Array.getElem?_eq_getElem cell⟩
    exact c.gone v hv
  refine ⟨sc', fun l hl => ?_, c.size, fun l => ?_, fun l hl => ?_⟩
  · rcases mem l hl with ⟨a, _⟩ | ⟨h, _⟩
    · exact a
    · cases h
  · by_cases e : l = b.ref.loc
    · subst e; exact .inr gone
    · exact .inl (c.rest l e)
  · by_cases e : l = b.ref.loc
    · subst e
      rcases old with old | old
      · exact (hl old).elim
      · rw [gone, old]
    · exact c.rest l e

theorem ownDrop (sc : Scope s.store S.store h env) {p : Place} (k : Ended.drop h p = some h') (n : Nat) :
    Own t 0 (do destroyRef (← placeRef prog n env p) (destroy prog n)) s fun _ s' =>
      Fewer h h' env S.store s.store s'.store := by
  cases p with
  | var x =>
    simp only [Ended.drop, Option.map_eq_some_iff] at k
    obtain ⟨g, k, rfl⟩ := k
    obtain ⟨rfl, k⟩ := read_some k
    obtain ⟨b, look, path, -, mem, hc, hx⟩ := sc.lookup k
    refine ((ownPlaceRef look n).bind (k' := 0) fun r st eq => ?_).weaken (Nat.zero_le _) fun _ _ h => h
    obtain ⟨rfl, eq⟩ := eq
    have eq : st = s.store := congrArg St.store eq
    subst eq
    obtain ⟨v, f, a, -⟩ := sc.same _ (hc rfl)
    exact (ownDestroyRef path a prog n false (.inl f)).weaken (Nat.le_refl _) fun _ s' c =>
      fewer_clear sc look hx c (sc.lt _ mem) (.inl (hc rfl))
  | _ => cases k

/-- The ends of the check, in turn. -/
theorem ownDrops (n : Nat) : ∀ {ps : List Place} {s : St} {h : Held}, Scope s.store S.store h env →
    Ended.drops ps h = some h' →
    Own t 0 (ps.forM fun p => do destroyRef (← placeRef prog n env p) (destroy prog n)) s fun _ s' =>
      Fewer h h' env S.store s.store s'.store
  | [], s, h, sc, k => by
    simp only [Ended.drops, List.foldlM_nil, Option.pure_def, Option.some.injEq] at k
    subst k
    exact .pure (.refl sc)
  | p :: ps, s, h, sc, k => by
    simp only [Ended.drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    change Own t 0 ((do destroyRef (← placeRef prog n env p) (destroy prog n)) >>= fun _ => ps.forM _) s _
    refine ((ownDrop sc k n).bind (k' := 0) fun _ st f => ?_).weaken (Nat.zero_le _) fun _ _ h => h
    exact (ownDrops n (s := { s with store := st }) f.scope k').weaken (Nat.le_refl _) fun _ s' f' => f.trans f'

theorem ownDropAll (sc : Scope s.store S.store h env) {ps : List Place} (k : Ended.drops ps h = some h') (n : Nat) :
    Own t 1 (dropAll prog n env ps) s fun _ s' => Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n => simp only [dropAll]; exact (Own.nested 1 (ownDrops n sc k)).weaken (by omega) fun _ _ h => h

theorem detDropNone {n : Nat} (hn : 1 ≤ n) : Det T 1 (dropAll prog n env []) S () S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [dropAll]
  exact Det.nested 1 (Det.pure (k := 0))

/-! # Operands -/

/-- What an operand of the run without ends gives when it is read. -/
def Readable (S : Array Value) (O : Operand) (w : Value) : Prop :=
  Flat w ∧ (O = .val w ∨ ∃ r, O = .loc r ∧ r.path = [] ∧ S[r.loc]? = some w)

/-- The two runs find an operand: the explicit one has its value, which nothing changes until the other reads
it, or both have the place of a variable that both read later. -/
def Pair (S : Array Value) (h : Held) (env : Env) (l : Option Late) (o O : Operand) : Prop :=
  match l with
  | none => ∃ w, Flat w ∧ o = .val w ∧
    (O = .val w ∨ ∃ r, O = .loc r ∧ r.path = [] ∧ S[r.loc]? = some w ∧ r.loc ∉ held h env ∧ r.loc < S.size)
  | some l => ∃ b, env.lookup l.name = some b ∧ b.ref.path = [] ∧ O = .loc b.ref ∧
    (o = .last b.ref l.ends ∨ o = .loc b.ref ∧ l.ends = [])

theorem detLoad {O : Operand} {w : Value} (r : Readable S.store O w) {n : Nat} (hn : 2 ≤ n) :
    Det T 1 (loadOperand prog n env O) S w S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨f, rfl | ⟨r, rfl, path, cell⟩⟩ := r
  · simp only [loadOperand]; exact Det.nested 1 (Det.pure (k := 0))
  · simp only [loadOperand]
    refine Det.nested 1 (k := 0) ((detRead path cell f true).bind ?_)
    rw [f.copied]; exact Det.pure

/-- What reading a late operand does. -/
def afterLoad (l : Option Late) (h : Held) : Option Held := match l with | none => some h | some l => l.load h

theorem ownLoad {l : Option Late} {o O : Operand} {g : Held} (sc : Scope s.store S.store h env)
    (p : Pair S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Own t 1 (loadOperand prog n env o) s fun w s' =>
      Readable S.store O w ∧ Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
  cases l with
  | none =>
    obtain ⟨w, f, rfl, r⟩ := p
    cases k
    simp only [loadOperand]
    refine (Own.nested 1 (k := 0) (.pure (P := fun w s' => Readable S.store O w ∧ Fewer h h env S.store s.store s'.store)
      ⟨⟨f, ?_⟩, .refl sc⟩)).weaken (by omega) fun _ _ h => h
    rcases r with r | ⟨r, a, b, c, -⟩
    · exact .inl r
    · exact .inr ⟨r, a, b, c⟩
  | some l =>
    obtain ⟨b, look, path, rfl, o'⟩ := p
    simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨_, k, k'⟩ := k
    obtain ⟨rfl, k⟩ := read_some k
    obtain ⟨b', look', -, -, -, hc, -⟩ := sc.lookup k
    rw [look] at look'; cases look'
    obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
    have loc (n : Nat) : Own t 1 (loadOperand prog n env (.loc b.ref)) s fun w s' => w = v ∧ s' = s := by
      cases n with
      | zero => exact Own.fuel
      | succ n =>
        simp only [loadOperand]
        refine (Own.nested 1 (k := 0) (P := fun w s' => w = v ∧ s' = s) ?_).weaken (by omega) fun _ _ h => h
        refine ((detRead path a f true).own.bind (k' := 0) fun w st eq => ?_).weaken (Nat.zero_le _) fun _ _ h => h
        obtain ⟨rfl, eq⟩ := eq
        rw [f.copied]
        exact .pure ⟨rfl, eq⟩
    have readable : Readable S.store (.loc b.ref) v := ⟨f, .inr ⟨_, rfl, path, a'⟩⟩
    rcases o' with rfl | ⟨rfl, e⟩
    · simp only [loadOperand]
      refine (Own.nested 1 (k := 0) (P := fun w s' => Readable S.store (.loc b.ref) w ∧ Fewer _ h' env S.store s.store s'.store) ?_).weaken
        (by omega) fun _ _ h => h
      rw [seqLeft_eq_bind]
      refine ((loc n).bind (k' := 0) fun w st eq => ?_).weaken (Nat.zero_le _) fun _ _ h => h
      obtain ⟨rfl, eq⟩ := eq
      have eq : st = s.store := congrArg St.store eq
      subst eq
      refine ((ownDropAll sc k' n).bind (k' := 0) fun _ st f => ?_).weaken (Nat.zero_le _) fun _ _ h => h
      exact .pure ⟨readable, f⟩
    · rw [e] at k'
      simp only [Ended.drops, List.foldlM_nil, Option.pure_def, Option.some.injEq] at k'
      subst k'
      exact (loc (n + 1)).weaken (Nat.le_refl _) fun w s' ⟨e, e'⟩ => by subst e; subst e'; exact ⟨readable, .refl sc⟩

end MojoGrimoire.Soundness.Ended
