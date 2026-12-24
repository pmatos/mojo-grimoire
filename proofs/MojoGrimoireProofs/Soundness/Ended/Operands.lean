import MojoGrimoireProofs.Soundness.Ended.LoadOrder

/-!
How an expression changes the memory of the two runs (`Moves`), and the operands
of a call before they are read.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program}

/-- How a computation in the variables `env` leaves both stores: cells that no variable with a value names keep
what they hold. -/
structure Moves (h h' : Held) (env : Env) (s S s' S' : Array Value) : Prop where
  scope : Scope s' S' h' env
  less : ∀ l ∈ held h' env, l ∈ held h env
  size : s.size ≤ s'.size
  size' : S.size ≤ S'.size
  left : ∀ l, l < s.size → l ∉ held h env → s'[l]? = s[l]?
  right : ∀ l, l < S.size → l ∉ held h env → S'[l]? = S[l]?

theorem Moves.refl {s S : Array Value} (sc : Scope s S h env) : Moves h h env s S s S :=
  ⟨sc, fun _ h => h, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Moves.trans {s S s' S' s'' S'' : Array Value} (a : Moves h h' env s S s' S') (b : Moves h' h'' env s' S' s'' S'') :
    Moves h h'' env s S s'' S'' where
  scope := b.scope
  less l hl := a.less l (b.less l hl)
  size := Nat.le_trans a.size b.size
  size' := Nat.le_trans a.size' b.size'
  left l lt hl := (b.left l (Nat.lt_of_lt_of_le lt a.size) fun h => hl (a.less l h)).trans (a.left l lt hl)
  right l lt hl := (b.right l (Nat.lt_of_lt_of_le lt a.size') fun h => hl (a.less l h)).trans (a.right l lt hl)

theorem Fewer.moves {S s s' : Array Value} (f : Fewer h h' env S s s') : Moves h h' env s S s' S :=
  ⟨f.scope, f.less, Nat.le_of_eq f.size.symm, Nat.le_refl _, fun l _ hl => f.rest l hl, fun _ _ _ => rfl⟩

/-- A state that says less. -/
theorem Moves.weaken {s S s' S' : Array Value} (m : Moves h h' env s S s' S') (sc : Scope s' S' h'' env)
    (less : ∀ l ∈ held h'' env, l ∈ held h' env) : Moves h h'' env s S s' S' :=
  ⟨sc, fun l hl => m.less l (less l hl), m.size, m.size', m.left, m.right⟩

theorem Pair.move {s S s' S' : Array Value} {l : Option Late} {o O : Operand} (p : Pair S h env l o O)
    (m : Moves h h' env s S s' S') : Pair S' h' env l o O := by
  cases l with
  | some l => exact p
  | none =>
    obtain ⟨w, f, a, b | ⟨r, b, c, d, e, g⟩⟩ := p
    · exact ⟨w, f, a, .inl b⟩
    · exact ⟨w, f, a, .inr ⟨r, b, c, by rw [m.right _ g e]; exact d, fun h => e (m.less _ h), Nat.lt_of_lt_of_le g m.size'⟩⟩

/-- An argument that waits for the operand `o` to be read, or holds its value already. -/
def Waits (own : Bool) (p : Pending) (o : Operand) : Prop :=
  if own then p = .copy o else p = .load o ∨ ∃ w, p = .arg (.value w) ∧ o = .val w

/-- The arguments that the two runs prepare for the parameters `ps`, as the check sees them. -/
inductive Args (S : Array Value) (h : Held) (env : Env) :
    List Param → List (Bool × Option Late) → List Name → List Pending → List Pending → Prop
  | nil : Args S h env [] [] [] [] []
  | place {prm : Param} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
      {x : Name} {b : Binding} : prm.conv = .mutable → env.lookup x = some b → b.ref.path = [] → x ≠ "$frame" →
      Args S h env ps ls ms qs Qs →
      Args S h env (prm :: ps) ((false, none) :: ls) (x :: ms) (.arg (.place b.ref) :: qs) (.arg (.place b.ref) :: Qs)
  | value {prm : Param} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
      {l : Option Late} {q Q : Pending} {o O : Operand} : prm.conv ≠ .mutable → Waits (prm.conv == .owned) q o →
      Waits (prm.conv == .owned) Q O → Pair S h env l o O → Args S h env ps ls ms qs Qs →
      Args S h env (prm :: ps) ((prm.conv == .owned, l) :: ls) ms (q :: qs) (Q :: Qs)

theorem Args.move {s S s' S' : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h env ps ls ms qs Qs) (m : Moves h h' env s S s' S') :
    Args S' h' env ps ls ms qs Qs := by
  induction a with
  | nil => exact .nil
  | place a b c d _ ih => exact .place a b c d ih
  | value a b c d _ ih => exact .value a b c (d.move m) ih

/-- What an argument gives when it is read from the store `S`. -/
def Yields (S : Array Value) (p : Pending) (a : Arg) : Prop :=
  (∃ r, p = .arg (.place r) ∧ a = .place r) ∨
    ∃ own o w, Waits own p o ∧ a = .value w ∧ Flat w ∧
      (o = .val w ∨ ∃ r, (o = .loc r ∨ ∃ ds, o = .last r ds) ∧ r.path = [] ∧ S[r.loc]? = some w)

/-- What the explicit run does when it reads one argument. -/
def Step (S : Array Value) (env : Env) (h : Held) (p : Pending) (h' : Held) : Prop :=
  ((∃ r, p = .arg (.place r)) ∧ h' = h) ∨
    ∃ own o O l g, Waits own p o ∧ Pair S g env l o O ∧ afterLoad l h = some h'

theorem Tri.nested {α : Type} {A : Nat → Prop} {F : Prop} {x : EvalM α} {P : α → St → Prop} (k : Nat)
    (free : F ∨ ∀ d, A d → k ≤ d) (h : Tri (fun d => A (d + k)) F t x s P) : Tri A F t (nested k x) s P := by
  intro d hd
  rw [runReadNested]
  split
  · rename_i less
    have less : d < k := less
    rcases free with f | f
    · exact .inl ⟨f, _, rfl⟩
    · have := f d hd; omega
  · rename_i enough
    have enough : ¬ d < k := enough
    have back : d - k + k = d := by omega
    rw [runReadBind]
    change (_ ∧ ∃ m, (match x.run (s.at t (d - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s)) = _) ∨ ∃ a s', (match x.run (s.at t (d - k)) with
      | (.ok a, s) => (releaseRead k a).run s
      | (.error e, s) => (.error e, s)) = _ ∧ _
    rcases h (d - k) (show A (d - k + k) by rwa [back]) with ⟨f, m, e⟩ | ⟨a, s', e, h⟩
    · exact .inl ⟨f, m, by rw [e]⟩
    · rw [e]
      refine .inr ⟨a, s', ?_, h⟩
      change (Except.ok a, s'.at t (d - k + k)) = _
      rw [back]

/-- The state of the explicit run while it reads the arguments. -/
def At (S : Array Value) (env : Env) (h₀ : Held) (s₀ : St) (h : Held) (s : St) : Prop :=
  Fewer h₀ h env S s₀.store s.store ∧ ∃ st, s = { s₀ with store := st }

theorem ownArg {h₀ : Held} {s₀ : St} {p : Pending} (n : Nat) (st : Step S.store env h p h')
    (a : At S.store env h₀ s₀ h s) :
    Tri (fun _ => True) True t (loadArg prog n env p) s fun a s' => Yields S.store p a ∧ At S.store env h₀ s₀ h' s' := by
  obtain ⟨f, st₀, rfl⟩ := a
  cases n with
  | zero => exact fun _ _ => .inl ⟨trivial, _, rfl⟩
  | succ n =>
    unfold loadArg
    refine Tri.nested 1 (.inl trivial) ?_
    rcases st with ⟨⟨r, rfl⟩, rfl⟩ | ⟨own, o, O, l, g, w, p', k⟩
    · exact .pure ⟨.inl ⟨r, rfl, rfl⟩, f, _, rfl⟩
    · have run (own : Bool) (q : Pending) (w : Waits own q o) : Tri (fun _ => True) True t (do pure (.value (← loadOperand prog n env o)))
          { s₀ with store := st₀ } fun a s' => Yields S.store q a ∧ At S.store env h₀ s₀ h' s' := by
        refine (((ownLoad (s := { s₀ with store := st₀ }) f.scope p' k n).weaken (Nat.zero_le _) fun _ _ h => h).tri).bind ?_
        rintro w' _ ⟨⟨⟨flat, r⟩, f'⟩, st, rfl⟩
        refine .pure ⟨.inr ⟨own, o, w', w, rfl, flat, ?_⟩, f.trans f', _, rfl⟩
        cases l with
        | none =>
          obtain ⟨w₂, -, rfl, r'⟩ := p'
          left
          rcases r with rfl | ⟨r, rfl, path, cell⟩
          · rcases r' with r' | ⟨_, r', -⟩ <;> cases r'; rfl
          · rcases r' with r' | ⟨_, r', _, c, -⟩ <;> cases r'
            rw [cell] at c; cases c; rfl
        | some l =>
          obtain ⟨b, look, path, rfl, o'⟩ := p'
          right
          rcases r with r | ⟨r, e, path, cell⟩
          · cases r
          · cases e
            refine ⟨b.ref, ?_, path, cell⟩
            rcases o' with o' | o'
            · exact .inr ⟨_, o'⟩
            · exact .inl o'.1
      cases own with
      | true => cases w; exact run true _ rfl
      | false =>
        rcases w with rfl | ⟨w, rfl, rfl⟩
        · exact run false _ (.inl rfl)
        · have none : l = none := by
            cases l with
            | none => rfl
            | some l =>
              obtain ⟨_, _, _, _, e | e⟩ := p'
              · cases e
              · cases e.1
          subst none
          cases k
          obtain ⟨w₂, flat, e, -⟩ := p'
          cases e
          exact .pure ⟨.inr ⟨false, _, w, .inr ⟨w, rfl, rfl⟩, rfl, flat, .inl rfl⟩, f, _, rfl⟩

theorem detArg {p : Pending} {a : Arg} (y : Yields S.store p a) (notLast : ∀ own r ds, ¬ Waits own p (.last r ds))
    {n : Nat} (hn : 3 ≤ n) : Det T 2 (loadArg prog n env p) S a S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold loadArg
  refine Det.nested 1 (k := 1) ?_
  rcases y with ⟨r, rfl, rfl⟩ | ⟨own, o, w, wait, rfl, flat, r⟩
  · exact Det.pure
  · have run : Det T 1 (do pure (Arg.value (← loadOperand prog n env o))) S (Arg.value w) S := by
      refine (detLoad (O := o) (w := w) ⟨flat, ?_⟩ (by omega)).bind Det.pure
      rcases r with r | ⟨r, rfl | ⟨ds, rfl⟩, h⟩
      · exact .inl r
      · exact .inr ⟨r, rfl, h⟩
      · exact (notLast _ _ _ wait).elim
    cases own with
    | true => cases wait; exact run
    | false =>
      rcases wait with rfl | ⟨w, rfl, rfl⟩
      · exact run
      · rcases r with r | ⟨_, r | ⟨_, r⟩, -⟩ <;> cases r
        exact Det.pure

end MojoGrimoire.Soundness.Ended
