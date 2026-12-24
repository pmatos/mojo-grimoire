import MojoGrimoireProofs.Soundness.Ended.CallStep

/-!
The end of the variables that a scope owns.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]
  {α β : Type}

/-- A store after some of the cells `L` were emptied. -/
structure Purged (L : Nat → Prop) (s s' : Array Value) : Prop where
  size : s'.size = s.size
  cells : ∀ l : Nat, s'[l]? = s[l]? ∨ s'[l]? = some .uninit
  rest : ∀ l, ¬ L l → s'[l]? = s[l]?
  grown : Grown s s'

theorem Purged.refl {L : Nat → Prop} {s : Array Value} : Purged L s s := ⟨rfl, fun _ => .inl rfl, fun _ _ => rfl, .refl⟩

theorem Purged.trans {L : Nat → Prop} {s s' s'' : Array Value} (a : Purged L s s') (b : Purged L s' s'') : Purged L s s'' where
  size := b.size.trans a.size
  cells l := by
    rcases b.cells l with e | e
    · rw [e]; exact a.cells l
    · exact .inr e
  rest l hl := (b.rest l hl).trans (a.rest l hl)
  grown := a.grown.trans b.grown

theorem Purged.imp {L L' : Nat → Prop} {s s' : Array Value} (a : Purged L s s') (imp : ∀ l, L l → L' l) : Purged L' s s' :=
  ⟨a.size, a.cells, fun l hl => a.rest l fun h => hl (imp l h), a.grown⟩

theorem Purged.plain {L : Nat → Prop} {s s' : Array Value} (a : Purged L s s') (p : ∀ (l : Nat) v, s[l]? = some v → isStruct v = false → Plain v) :
    ∀ (l : Nat) v, s'[l]? = some v → isStruct v = false → Plain v := by
  intro l v hv
  rcases a.cells l with e | e
  · exact p l v (e ▸ hv)
  · rw [e] at hv; cases hv; exact fun _ => .inl rfl

/-- The cells of the variables of `env` that it owns. -/
def Owned (env : Env) (l : Nat) : Prop := ∃ p ∈ env, p.2.owned = true ∧ p.2.ref.loc = l

/-- A cell that holds no struct was emptied. -/
theorem Cleared.purged {L : Nat → Prop} {l : Nat} {v : Value} {s s' : Array Value} (c : Cleared s s' l) (cell : s[l]? = some v)
    (no : isStruct v = false) (is : L l) : Purged L s s' := by
  refine ⟨c.size, fun k => ?_, fun k hk => c.rest k fun e => hk (e ▸ is), Grown.some (L := (· = l)) (fun k _ h => c.rest k h) fun k e _ => ?_⟩
  · by_cases e : k = l
    · subst e; exact .inr (c.gone _ cell)
    · exact .inl (c.rest k e)
  · subst e; exact ⟨⟨v, cell, no⟩, .uninit, c.gone _ cell, rfl⟩

/-- The variables that `env` owns are whole cells of the store `s`, and none holds a struct. -/
def Fit (env : Env) (s : Array Value) : Prop := ∀ p ∈ env, p.2.owned = true → p.2.ref.path = [] ∧ Loose s p.2.ref.loc

theorem Scope.fit {s S : Array Value} (sc : Scope s S h env) : Fit env s ∧ Fit env S := by
  have all : ∀ p ∈ env, p.2.owned = true → p.2.ref.path = [] ∧ Loose s p.2.ref.loc ∧ Loose S p.2.ref.loc := by
    induction sc with
    | nil => intro p hp; cases hp
    | mark b o _ ih =>
      intro p hp own
      cases hp with
      | head => rw [o] at own; cases own
      | tail _ hp => exact ih p hp own
    | var _ path _ _ _ loose _ _ _ ih =>
      intro p hp own
      cases hp with
      | head => exact ⟨path, loose⟩
      | tail _ hp => exact ih p hp own
    | lent _ _ o _ _ _ _ _ ih =>
      intro p hp own
      cases hp with
      | head => rw [o] at own; cases own
      | tail _ hp => exact ih p hp own
  exact ⟨fun p hp own => ⟨(all p hp own).1, (all p hp own).2.1⟩, fun p hp own => ⟨(all p hp own).1, (all p hp own).2.2⟩⟩

theorem fit_sub {env env' : Env} {s s' : Array Value} (f : Fit env s) (sub : ∀ p ∈ env', p ∈ env) (g : Grown s s') : Fit env' s' :=
  fun p hp own => ⟨(f p (sub p hp) own).1, g.loose (f p (sub p hp) own).2⟩

theorem fit_but {me : Option Nat} {env : Env} {s s' : Array Value} (f : Fit env s) (g : GrownBut me s s') : Fit env s' :=
  fun p hp own => ⟨(f p hp own).1, g.loose (f p hp own).2⟩

theorem ownPurge (prog : Program) (n : Nat) {L : Nat → Prop} : ∀ {env : Env} {s : St} (_ : Fit env s.store) (_ :
    ∀ l, Owned env l → L l)
    (_ : ∀ (l : Nat) v, s.store[l]? = some v → isStruct v = false → Plain v),
    Own t (env.forM fun (_, b) => do if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)) s
      fun _ s' => Purged L s.store s'.store
  | [], s, _, _, _ => .pure .refl
  | (x, b) :: env, s, fit, sub, plain => by
    change Own t ((if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure ()) >>= fun _ => env.forM _) s _
    have one : Own t (if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure ()) s
        fun _ s' => Purged L s.store s'.store := by
      split
      · rename_i own
        obtain ⟨path, v, cell, no⟩ := fit _ (.head _) own
        exact (ownDestroyRef path cell prog n true (.inr ⟨plain _ _ cell no, rfl⟩)).weaken fun _ s' c =>
          c.purged cell no (sub _ ⟨_, .head _, own, rfl⟩)
      · exact .pure .refl
    refine one.and fun _ st p => ?_
    exact (ownPurge prog n (s := { s with store := st }) (fit_sub fit (fun _ h => .tail _ h) p.grown)
      (fun l ⟨p', hp, o⟩ => sub l ⟨p', .tail _ hp, o⟩) (p.plain plain)).weaken fun _ s' p' => p.trans p'

theorem detPurge (prog : Program) {L : Nat → Prop} : ∀ {env : Env} {S : St} (_ :
    Fit env S.store) (_ : ∀ l, Owned env l → L l)
    (_ : ∀ (l : Nat) v, S.store[l]? = some v → isStruct v = false → Plain v),
    ∃ st, Det T (fun n => env.forM fun (_, b) => do if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)) S
      () { S with store := st } ∧
      Purged L S.store st
  | [], S, _, _, _ => ⟨S.store, .pure, .refl⟩
  | (x, b) :: env, S, fit, sub, plain => by
    have one : ∃ st, Det T (fun n => if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true) else Pure.pure
        ()) S () { S with store := st } ∧
        Purged L S.store st := by
      split
      · rename_i own
        obtain ⟨path, v, cell, no⟩ := fit _ (.head _) own
        obtain ⟨st, det, c⟩ := detDestroyRef (T := T) path cell prog true (.inr ⟨plain _ _ cell no, rfl⟩)
        exact ⟨st, det, c.purged cell no (sub _ ⟨_, .head _, own, rfl⟩)⟩
      · exact ⟨S.store, .pure, .refl⟩
    obtain ⟨st, d, p⟩ := one
    obtain ⟨st', d', p'⟩ := detPurge (S := { S with store := st }) prog (env := env) (L := L) (fit_sub fit (fun _ h => .tail _ h) p.grown)
      (fun l ⟨p', hp, o⟩ => sub l ⟨p', .tail _ hp, o⟩) (p.plain plain)
    exact ⟨st', d.bind d', p.trans p'⟩

theorem ownDestroyOwned (prog : Program) (n : Nat) {L : Nat → Prop} (fit : Fit env s.store) (sub : ∀ l, Owned env l → L l)
    (plain : ∀ (l : Nat) v, s.store[l]? = some v → isStruct v = false → Plain v) :
    Own t (destroyOwned prog n env) s fun _ s' => Purged L s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [destroyOwned]
    exact (Own.nested 1 (ownPurge prog n (fit_sub fit (fun p hp => List.mem_reverse.mp hp) .refl)
      (fun l ⟨p, hp, o⟩ => sub l ⟨p, List.mem_reverse.mp hp, o⟩) plain))

theorem detDestroyOwned (prog : Program) {L : Nat → Prop} (fit : Fit env S.store) (sub : ∀ l, Owned env l → L l)
    (plain : ∀ (l : Nat) v, S.store[l]? = some v → isStruct v = false → Plain v) :
    ∃ st, Det T (fun n => destroyOwned prog n env) S () { S with store := st } ∧ Purged L S.store st := by
  obtain ⟨st, d, p⟩ := detPurge (T := T) prog (fit_sub fit (fun p hp => List.mem_reverse.mp hp) .refl)
      (fun l ⟨p, hp, o⟩ => sub l ⟨p, List.mem_reverse.mp hp, o⟩) plain
  exact ⟨st, Det.succ (by simp only [destroyOwned]; exact Det.nested 1 d), p⟩

end MojoGrimoire.Soundness.Ended
