import MojoGrimoireProofs.Soundness.Ended.CallStep

/-!
The end of the variables that a scope owns.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {c : Nat}
  {α β : Type}

/-- A store after some of the cells `L` were emptied. -/
structure Purged (L : Nat → Prop) (s s' : Array Value) : Prop where
  size : s'.size = s.size
  cells : ∀ l : Nat, s'[l]? = s[l]? ∨ s'[l]? = some .uninit
  rest : ∀ l, ¬ L l → s'[l]? = s[l]?

theorem Purged.refl {L : Nat → Prop} {s : Array Value} : Purged L s s := ⟨rfl, fun _ => .inl rfl, fun _ _ => rfl⟩

theorem Purged.trans {L : Nat → Prop} {s s' s'' : Array Value} (a : Purged L s s') (b : Purged L s' s'') : Purged L s s'' where
  size := b.size.trans a.size
  cells l := by
    rcases b.cells l with e | e
    · rw [e]; exact a.cells l
    · exact .inr e
  rest l hl := (b.rest l hl).trans (a.rest l hl)

theorem Purged.imp {L L' : Nat → Prop} {s s' : Array Value} (a : Purged L s s') (imp : ∀ l, L l → L' l) : Purged L' s s' :=
  ⟨a.size, a.cells, fun l hl => a.rest l fun h => hl (imp l h)⟩

theorem Purged.plain {L : Nat → Prop} {s s' : Array Value} (a : Purged L s s') (p : ∀ (l : Nat) v, s[l]? = some v → Plain v) :
    ∀ (l : Nat) v, s'[l]? = some v → Plain v := by
  intro l v hv
  rcases a.cells l with e | e
  · exact p l v (e ▸ hv)
  · rw [e] at hv; cases hv; exact .inl rfl

/-- The cells of the variables of `env` that it owns. -/
def Owned (env : Env) (l : Nat) : Prop := ∃ p ∈ env, p.2.owned = true ∧ p.2.ref.loc = l

/-- The variables that `env` owns are whole cells of a store with `k` cells. -/
def Fit (env : Env) (k : Nat) : Prop := ∀ p ∈ env, p.2.owned = true → p.2.ref.path = [] ∧ p.2.ref.loc < k

theorem Scope.fit {s S : Array Value} (sc : Scope s S h env) : Fit env s.size := by
  induction sc with
  | nil => intro p hp; cases hp
  | mark b o _ ih =>
    intro p hp own
    cases hp with
    | head => rw [o] at own; cases own
    | tail _ hp => exact ih p hp own
  | var _ path _ lt _ _ _ ih =>
    intro p hp own
    cases hp with
    | head => exact ⟨path, lt⟩
    | tail _ hp => exact ih p hp own

theorem ownPurge (prog : Program) (n : Nat) {L : Nat → Prop} : ∀ {env : Env} {s : St} (_ : Fit env s.store.size) (_ :
    ∀ l, Owned env l → L l)
    (_ : ∀ (l : Nat) v, s.store[l]? = some v → Plain v),
    Own t 0 (env.forM fun (_, b) => do if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)) s
      fun _ s' => Purged L s.store s'.store
  | [], s, _, _, _ => .pure .refl
  | (x, b) :: env, s, fit, sub, plain => by
    change Own t 0 ((if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure ()) >>= fun _ => env.forM _) s _
    have one : Own t 0 (if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure ()) s
        fun _ s' => Purged L s.store s'.store := by
      split
      · rename_i own
        obtain ⟨path, lt⟩ := fit _ (.head _) own
        have cell : s.store[b.ref.loc]? = some s.store[b.ref.loc] := Array.getElem?_eq_getElem lt
        refine (ownDestroyRef path cell prog n true (.inr ⟨plain _ _ cell, rfl⟩)).weaken (Nat.le_refl _) fun _ s' c => ?_
        refine ⟨c.size, fun l => ?_, fun l hl => c.rest l fun e => hl (sub l ⟨_, .head _, own, e.symm⟩)⟩
        by_cases e : l = b.ref.loc
        · subst e; exact .inr (c.gone _ cell)
        · exact .inl (c.rest l e)
      · exact .pure .refl
    refine one.and fun _ st p => ?_
    refine (ownPurge prog n (s := { s with store := st }) (fun p' hp own => ?_) (fun l ⟨p', hp, o⟩ => sub l ⟨p', .tail _ hp, o⟩)
      (p.plain plain)).weaken (Nat.le_refl _) fun _ s' p' => p.trans p'
    rw [show st.size = s.store.size from p.size]
    exact fit p' (.tail _ hp) own

theorem detPurge (prog : Program) {n : Nat} (hn : 1 ≤ n) {L : Nat → Prop} : ∀ {env : Env} {S : St} (_ :
    Fit env S.store.size) (_ : ∀ l, Owned env l → L l)
    (_ : ∀ (l : Nat) v, S.store[l]? = some v → Plain v),
    ∃ st, Det T 3 (env.forM fun (_, b) => do if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)) S
      () { S with store := st } ∧
      Purged L S.store st
  | [], S, _, _, _ => ⟨S.store, .pure, .refl⟩
  | (x, b) :: env, S, fit, sub, plain => by
    have one : ∃ st, Det T 3 (if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure
        ()) S () { S with store := st } ∧
        Purged L S.store st := by
      split
      · rename_i own
        obtain ⟨path, lt⟩ := fit _ (.head _) own
        have cell : S.store[b.ref.loc]? = some S.store[b.ref.loc] := Array.getElem?_eq_getElem lt
        obtain ⟨st, det, c⟩ := detDestroyRef (T := T) path cell prog hn true (.inr ⟨plain _ _ cell, rfl⟩)
        refine ⟨st, det, c.size, fun l => ?_, fun l hl => c.rest l fun e => hl (sub l ⟨_, .head _, own, e.symm⟩)⟩
        by_cases e : l = b.ref.loc
        · subst e; exact .inr (c.gone _ cell)
        · exact .inl (c.rest l e)
      · exact ⟨S.store, .pure, .refl⟩
    obtain ⟨st, d, p⟩ := one
    obtain ⟨st', d', p'⟩ := detPurge (S := { S with store := st }) prog hn (env := env) (L := L) (fun p' hp own => by
      rw [show st.size = S.store.size from p.size]
      exact fit p' (.tail _ hp) own) (fun l ⟨p', hp, o⟩ => sub l ⟨p', .tail _ hp, o⟩) (p.plain plain)
    exact ⟨st', d.bind d', p.trans p'⟩

theorem fit_sub {env env' : Env} {k k' : Nat} (f : Fit env k) (sub : ∀ p ∈ env', p ∈ env) (le : k ≤ k') : Fit env' k' :=
  fun p hp own => ⟨(f p (sub p hp) own).1, Nat.lt_of_lt_of_le (f p (sub p hp) own).2 le⟩

theorem ownDestroyOwned (prog : Program) (n : Nat) {L : Nat → Prop} (fit : Fit env s.store.size) (sub : ∀ l, Owned env l → L l)
    (plain : ∀ (l : Nat) v, s.store[l]? = some v → Plain v) :
    Own t 1 (destroyOwned prog n env) s fun _ s' => Purged L s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [destroyOwned]
    exact (Own.nested 1 (ownPurge prog n (fit_sub fit (fun p hp => List.mem_reverse.mp hp) (Nat.le_refl _))
      (fun l ⟨p, hp, o⟩ => sub l ⟨p, List.mem_reverse.mp hp, o⟩) plain)).weaken (by omega) fun _ _ h => h

theorem detDestroyOwned (prog : Program) {n : Nat} (hn : 2 ≤ n) {L : Nat → Prop} (fit : Fit env S.store.size) (sub : ∀ l, Owned env l → L l)
    (plain : ∀ (l : Nat) v, S.store[l]? = some v → Plain v) :
    ∃ st, Det T 4 (destroyOwned prog n env) S () { S with store := st } ∧ Purged L S.store st := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨st, d, p⟩ := detPurge (T := T) prog (n := n) (by omega) (fit_sub fit (fun p hp => List.mem_reverse.mp hp) (Nat.le_refl _))
      (fun l ⟨p, hp, o⟩ => sub l ⟨p, List.mem_reverse.mp hp, o⟩) plain
  exact ⟨st, by simp only [destroyOwned]; exact Det.nested 1 d, p⟩

end MojoGrimoire.Soundness.Ended
