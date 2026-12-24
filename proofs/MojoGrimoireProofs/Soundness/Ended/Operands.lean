import MojoGrimoireProofs.Soundness.Ended.Loads

/-!
How an expression changes the memory of the two runs (`Moves`), and the operands
of a call before they are read.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]

/-- How a computation in the variables `env` leaves both stores: cells that no variable with a value names keep
what they hold, and so do structs. -/
structure Moves (h h' : Held) (env : Env) (s S s' S' : Array Value) : Prop where
  scope : Scope s' S' h' env
  less : ∀ l ∈ held h' env, l ∈ held h env
  grown : Grown s s'
  grown' : Grown S S'
  left : ∀ l, l < s.size → l ∉ held h env → s'[l]? = s[l]?
  right : ∀ l, l < S.size → l ∉ held h env → S'[l]? = S[l]?

theorem Moves.refl {s S : Array Value} (sc : Scope s S h env) : Moves h h env s S s S :=
  ⟨sc, fun _ h => h, .refl, .refl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Moves.size {s S s' S' : Array Value} (m : Moves h h' env s S s' S') : s.size ≤ s'.size := m.grown.size

theorem Moves.size' {s S s' S' : Array Value} (m : Moves h h' env s S s' S') : S.size ≤ S'.size := m.grown'.size

theorem Moves.trans {s S s' S' s'' S'' : Array Value} (a : Moves h h' env s S s' S') (b : Moves h' h'' env s' S' s'' S'') :
    Moves h h'' env s S s'' S'' where
  scope := b.scope
  less l hl := a.less l (b.less l hl)
  grown := a.grown.trans b.grown
  grown' := a.grown'.trans b.grown'
  left l lt hl := (b.left l (Nat.lt_of_lt_of_le lt a.size) fun h => hl (a.less l h)).trans (a.left l lt hl)
  right l lt hl := (b.right l (Nat.lt_of_lt_of_le lt a.size') fun h => hl (a.less l h)).trans (a.right l lt hl)

theorem Fewer.moves {S s s' : Array Value} (f : Fewer h h' env S s s') : Moves h h' env s S s' S :=
  ⟨f.scope, f.less, f.grown, .refl, fun l _ hl => f.rest l hl, fun _ _ _ => rfl⟩

/-- A state that says less. -/
theorem Moves.weaken {s S s' S' : Array Value} (m : Moves h h' env s S s' S') (sc : Scope s' S' h'' env)
    (less : ∀ l ∈ held h'' env, l ∈ held h' env) : Moves h h'' env s S s' S' :=
  ⟨sc, fun l hl => m.less l (less l hl), m.grown, m.grown', m.left, m.right⟩

theorem Pair.move {s S s' S' : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O)
    (m : Moves h h' env s S s' S') : Pair s' S' h' env l o O := by
  cases l with
  | some l =>
    obtain ⟨b, r, look, leads, rest⟩ := p
    exact ⟨b, r, look, leads.grown m.grown m.grown', rest⟩
  | none =>
    obtain ⟨w, f, a, b | ⟨r, b, d, e, g⟩⟩ := p
    · exact ⟨w, f, a, .inl b⟩
    · exact ⟨w, f, a, .inr ⟨r, b, d.cell (m.right _ g e), fun h => e (m.less _ h), Nat.lt_of_lt_of_le g m.size'⟩⟩

theorem Pair.grown {s S s' : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) (g : Grown s s') :
    Pair s' S h env l o O := by
  cases l with
  | none => exact p
  | some l =>
    obtain ⟨b, r, look, leads, rest⟩ := p
    exact ⟨b, r, look, leads.grown g .refl, rest⟩

/-- An argument that waits for the operand `o` to be read, or holds its value already. -/
def Waits (own : Bool) (p : Pending) (o : Operand) : Prop :=
  if own then p = .copy o else p = .load o ∨ ∃ w, p = .arg (.value w) ∧ o = .val w

/-- A struct as an argument: the place `r` of one, in the cell of a variable, or the cell `r` made for a new one, one
of those from `k`. The arguments after it make their cells after that. -/
inductive Borrows (env : Env) (k : Nat) (r : Ref) : Arg → Nat → Prop
  | place {x : Name} {b : Binding} : env.lookup x = some b → x ≠ "$frame" → r.loc = b.ref.loc → Borrows env k r (.place r) k
  | temp : r.path = [] → k ≤ r.loc → Borrows env k r (.temp r) (r.loc + 1)

/-- The arguments that the two runs prepare for the parameters `ps`, as the check sees them. The cells made for new
structs are from `k`. -/
inductive Args (q : Program) (s S : Array Value) (h : Held) (env : Env) :
    Nat → List Param → List (Bool × Option Late) → List Name → List Pending → List Pending → Prop
  | nil {k : Nat} : Args q s S h env k [] [] [] [] []
  | struct {k k' : Nat} {prm : Param} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
      {a : Arg} {r : Ref} {t : Parts} : Ended.param q prm = some { full := false, parts := some t } → Lent s S t r →
      Borrows env k r a k' → Args q s S h env k' ps ls ms qs Qs →
      Args q s S h env k (prm :: ps) ((false, none) :: ls) ms (.arg a :: qs) (.arg a :: Qs)
  | place {k : Nat} {prm : Param} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
      {x : Name} {b : Binding} : prm.conv = .mutable → env.lookup x = some b → b.ref.path = [] → x ≠ "$frame" →
      Args q s S h env k ps ls ms qs Qs →
      Args q s S h env k (prm :: ps) ((false, none) :: ls) (x :: ms) (.arg (.place b.ref) :: qs) (.arg (.place b.ref) :: Qs)
  | value {k : Nat} {prm : Param} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
      {l : Option Late} {p Q : Pending} {o O : Operand} : prm.conv ≠ .mutable ∧ scalarParam prm = true → Waits (prm.conv == .owned) p o →
      Waits (prm.conv == .owned) Q O → Pair s S h env l o O → Args q s S h env k ps ls ms qs Qs →
      Args q s S h env k (prm :: ps) ((prm.conv == .owned, l) :: ls) ms (p :: qs) (Q :: Qs)

theorem Args.move {q : Program} {k : Nat} {s S s' S' : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) (m : Moves h h' env s S s' S') :
    Args q s' S' h' env k ps ls ms qs Qs := by
  induction a with
  | nil => exact .nil
  | struct a b c _ ih => exact .struct a (b.grown m.grown m.grown') c ih
  | place a b c d _ ih => exact .place a b c d ih
  | value a b c d _ ih => exact .value a b c (d.move m) ih

/-- The cells made for structs are from any lower number. -/
theorem Args.from {q : Program} {k k' : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) (le : k' ≤ k) : Args q s S h env k' ps ls ms qs Qs := by
  induction a with
  | nil => exact .nil
  | struct a b c d ih =>
    cases c with
    | place look no e => exact .struct a b (.place look no e) (ih le)
    | temp p l => exact .struct a b (.temp p (Nat.le_trans le l)) d
  | place a b c d _ ih => exact .place a b c d (ih le)
  | value a b c d _ ih => exact .value a b c d (ih le)

/-- The value that the operand `o` gives, read from the store `S`. -/
def Gives (S : Array Value) (o : Operand) (w : Value) : Prop :=
  o = .val w ∨ ∃ r, (o = .loc r ∨ ∃ ds, o = .last r ds) ∧ Has S r w

/-- An argument waits for an element that its list no longer has. -/
def Gone (S : Array Value) (p : Pending) : Prop := ∃ own o, Waits own p o ∧ Missing S o

/-- A place or a cell as an argument, which waits for nothing. -/
def Fixed (a : Arg) : Prop := (∃ r, a = .place r) ∨ ∃ r, a = .temp r

theorem Borrows.fixed {k k' : Nat} {r : Ref} {a : Arg} (b : Borrows env k r a k') : Fixed a := by
  cases b with
  | place => exact .inl ⟨r, rfl⟩
  | temp => exact .inr ⟨r, rfl⟩

/-- What an argument gives when it is read from the store `S`. -/
def Yields (S : Array Value) (p : Pending) (a : Arg) : Prop :=
  p = .arg a ∧ Fixed a ∨
    ∃ own o w, Waits own p o ∧ a = .value w ∧ Flat w ∧
      Gives S o w

/-- What the explicit run does when it reads one argument. -/
def Step (s S : Array Value) (env : Env) (h : Held) (p : Pending) (h' : Held) : Prop :=
  ((∃ a, p = .arg a ∧ Fixed a) ∧ h' = h) ∨
    ∃ own o O l g, Waits own p o ∧ Pair s S g env l o O ∧ afterLoad l h = some h'

theorem Fails.nested {α : Type} {x : EvalM α} {E : Machine → Prop} {d k : Nat} (enough : k ≤ d) (h : Fails x (s.at t (d - k)) E) :
    Fails (nested k x) (s.at t d) E := by
  obtain ⟨m, e, h⟩ := h
  exact ⟨m, by rw [run_nested enough, e], h⟩

theorem Tri.nested {α : Type} {own : Bool} {x : Nat → EvalM α} {P : α → St → Prop} {E : Machine → Prop} (k : Nat) (h : Tri own t x s P E) :
    Tri own t (fun N => nested k (x N)) s P E := by
  cases own with
  | true =>
    intro N d
    by_cases enough : k ≤ d
    · rcases h N (d - k) with ⟨m, e⟩ | ⟨a, s', e, h⟩ | h
      · exact .inl ⟨m, by rw [run_nested enough, e]⟩
      · rw [run_nested enough, e]
        refine .inr (.inl ⟨a, s', ?_, h⟩)
        change (Except.ok a, s'.at t (d - k + k)) = _
        rw [Nat.sub_add_cancel enough]
      · exact .inr (.inr (h.nested enough))
    · rw [runReadNested, ite_eq_left (by change d < k; omega)]
      exact .inl ⟨_, rfl⟩
  | false =>
    rcases h with ⟨a, s', e, h⟩ | ⟨K, h⟩
    · exact .inl ⟨a, s', e.nested k, h⟩
    · exact .inr ⟨K + k, fun N D hN hD => (h N (D - k) (by omega) (by omega)).nested (by omega)⟩

/-- The other run may have a unit of fuel more. -/
theorem Tri.succ {α : Type} {x : Nat → EvalM α} {P : α → St → Prop} {E : Machine → Prop}
    (h : Tri false t (fun n => x (n + 1)) s P E) : Tri false t x s P E := by
  rcases h with ⟨a, s', e, h⟩ | ⟨K, h⟩
  · exact .inl ⟨a, s', e.succ, h⟩
  · refine .inr ⟨K + 1, fun N D hN hD => ?_⟩
    have := h (N - 1) D (by omega) (by omega)
    simp only [Nat.sub_add_cancel (show 1 ≤ N by omega)] at this
    exact this

/-- The state of the explicit run while it reads the arguments. -/
def At (S : Array Value) (env : Env) (h₀ : Held) (s₀ : St) (h : Held) (s : St) : Prop :=
  Fewer h₀ h env S s₀.store s.store ∧ ∃ st, s = { s₀ with store := st }

theorem Pair.missing {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) : Missing S o ↔ l ≠ none ∧ Missing S O := by
  cases l with
  | none =>
    obtain ⟨w, -, rfl, -⟩ := p
    exact ⟨fun ⟨_, e, _⟩ => by (rcases e with e | ⟨_, e⟩ <;> cases e), fun h => absurd rfl h.1⟩
  | some l =>
    obtain ⟨b, r, -, -, rfl, rfl | ⟨rfl, -⟩⟩ := p
    · exact ⟨fun ⟨_, e, m⟩ => by (rcases e with e | ⟨_, e⟩ <;> cases e); exact ⟨by simp, r, .inl rfl, m⟩,
        fun ⟨_, _, e, m⟩ => by (rcases e with e | ⟨_, e⟩ <;> cases e); exact ⟨r, .inr ⟨_, rfl⟩, m⟩⟩
    · exact ⟨fun m => ⟨by simp, m⟩, fun m => m.2⟩

theorem Pair.gives {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) :
    (Gives S o v → Gives S O v) ∧ (Readable S O v → Gives S o v) := by
  cases l with
  | none =>
    obtain ⟨w, f, rfl, r⟩ := p
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rcases g with g | ⟨_, g | ⟨_, g⟩, -⟩ <;> cases g
      exact r.imp id fun ⟨r, e, has, _⟩ => ⟨r, .inl e, has⟩
    · have : v = w := g.unique ⟨f, r.imp id fun ⟨r, e, has, _⟩ => ⟨r, e, has⟩⟩
      exact .inl (by rw [this])
  | some l =>
    obtain ⟨b, r, -, -, rfl, o'⟩ := p
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rcases o' with rfl | ⟨rfl, -⟩ <;> rcases g with g | ⟨_, g | ⟨_, g⟩, has⟩ <;> cases g <;> exact .inr ⟨r, .inl rfl, has⟩
    · obtain ⟨-, g | ⟨_, g, has⟩⟩ := g <;> cases g
      exact .inr ⟨r, o'.symm.imp (·.1) fun e => ⟨_, e⟩, has⟩

/-- An operand of either run is no variable that a call moves. -/
theorem Pair.still {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) (r : Ref) (last : Bool) :
    o ≠ .moved r last := by
  cases l with
  | none => obtain ⟨w, -, rfl, -⟩ := p; simp
  | some l => obtain ⟨_, _, -, -, -, rfl | ⟨rfl, -⟩⟩ := p <;> simp

theorem Pair.still' {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) (r : Ref) (last : Bool) :
    O ≠ .moved r last := by
  cases l with
  | none => obtain ⟨w, -, -, rfl | ⟨_, rfl, -⟩⟩ := p <;> simp
  | some l => obtain ⟨_, _, -, -, rfl, -⟩ := p; simp

/-- An operand that an argument copies is read, when it is no variable that the call moves. -/
theorem loadArg_copy {load : Operand → EvalM Value} {getter : GetterCall} {drop : List Place → EvalM Unit}
    {locate : Place → EvalM Ref} {move : Value → EvalM Value} {o : Operand} (still : ∀ r last, o ≠ .moved r last) :
    loadArgWith env load getter drop locate move (.copy o) = (do pure (.value (← load o))) := by
  cases o <;> first | rfl | exact absurd rfl (still _ _)

theorem ownArg {h₀ : Held} {s₀ : St} {p : Pending} (n : Nat) (st : Step s₀.store S.store env h p h')
    (a : At S.store env h₀ s₀ h s) :
    Tri true t (fun _ => loadArg prog n env p) s (fun a s' => Yields S.store p a ∧ At S.store env h₀ s₀ h' s')
      (Stopped s₀ (Gone S.store p)) := by
  obtain ⟨f, st₀, rfl⟩ := a
  cases n with
  | zero => exact fun _ _ => .inl ⟨_, rfl⟩
  | succ n =>
    unfold loadArg
    refine Tri.nested 1 ?_
    rcases st with ⟨⟨a, rfl, fixed⟩, rfl⟩ | ⟨own, o, O, l, g, w, p', k⟩
    · exact .pure ⟨.inl ⟨rfl, fixed⟩, f, _, rfl⟩
    · have run (own : Bool) (q : Pending) (w : Waits own q o) : Tri true t (fun _ => do pure (.value (← loadOperand prog n env o)))
          { s₀ with store := st₀ } (fun a s' => Yields S.store q a ∧ At S.store env h₀ s₀ h' s') (Stopped s₀ (Gone S.store q)) := by
        cases l with
        | none =>
          obtain ⟨w', flat, rfl, r⟩ := p'
          cases k
          cases n with
          | zero => exact fun _ _ => .inl ⟨_, rfl⟩
          | succ n =>
            simp only [loadOperand]
            refine (Tri.nested 1 (.pure (P := fun v s' => v = w' ∧ s' = { s₀ with store := st₀ }) ⟨rfl, rfl⟩)).bind ?_
            rintro _ _ ⟨rfl, rfl⟩
            exact .pure ⟨.inr ⟨own, _, _, w, rfl, flat, .inl rfl⟩, f, _, rfl⟩
        | some l =>
          refine ((triLoad (s := { s₀ with store := st₀ }) f.scope (p'.grown f.grown) k n).fails (E' := Stopped s₀ (Gone S.store q))
            fun m h => ⟨⟨own, o, w, p'.missing.mpr ⟨by simp, h.1⟩⟩, h.2⟩).bind ?_
          rintro w' _ ⟨⟨r, f'⟩, st, rfl⟩
          exact .pure ⟨.inr ⟨own, o, w', w, rfl, r.1, p'.gives.2 r⟩, f.trans f', _, rfl⟩
      cases own with
      | true => cases w; rw [loadArg_copy p'.still]; exact run true _ rfl
      | false =>
        rcases w with rfl | ⟨w, rfl, rfl⟩
        · exact run false _ (.inl rfl)
        · have none : l = none := by
            cases l with
            | none => rfl
            | some l =>
              obtain ⟨_, _, _, _, _, e | e⟩ := p'
              · cases e
              · cases e.1
          subst none
          cases k
          obtain ⟨w₂, flat, e, -⟩ := p'
          cases e
          exact .pure ⟨.inr ⟨false, _, w, .inr ⟨w, rfl, rfl⟩, rfl, flat, .inl rfl⟩, f, _, rfl⟩

theorem detArg {p : Pending} (y : (∃ a, Yields S.store p a) ∨ Gone S.store p) (notLast : ∀ own r ds, ¬ Waits own p (.last r ds)) :
    Tri false T (fun n => loadArg prog n env p) S (fun a S' => Yields S.store p a ∧ S' = S) (Stopped S (Gone S.store p)) := by
  rcases y with ⟨a, y⟩ | ⟨own, o, wait, m⟩
  · refine Tri.weaken (P := fun b S' => b = a ∧ S' = S) (Det.tri ?_) fun _ _ ⟨e, e'⟩ => ⟨e ▸ y, e'⟩
    refine Det.succ ?_
    unfold loadArg
    refine Det.nested 1 ?_
    rcases y with ⟨rfl, -⟩ | ⟨own, o, w, wait, rfl, flat, r⟩
    · exact Det.pure
    · have run : Det T (fun n => do pure (Arg.value (← loadOperand prog n env o))) S (Arg.value w) S := by
        refine (detLoad (O := o) (w := w) ⟨flat, ?_⟩).bind Det.pure
        rcases r with r | ⟨r, rfl | ⟨ds, rfl⟩, h⟩
        · exact .inl r
        · exact .inr ⟨r, rfl, h⟩
        · exact (notLast _ _ _ wait).elim
      cases own with
      | true =>
        cases wait
        have still (r' : Ref) (last : Bool) : o ≠ .moved r' last := by rcases r with rfl | ⟨_, rfl | ⟨_, rfl⟩, -⟩ <;> simp
        simp only [loadArg_copy still]
        exact run
      | false =>
        rcases wait with rfl | ⟨w, rfl, rfl⟩
        · exact run
        · rcases r with r | ⟨_, r | ⟨_, r⟩, -⟩ <;> cases r
          exact Det.pure
  · obtain ⟨r, e, lacks⟩ := m
    have loc : o = .loc r := by
      rcases e with e | ⟨ds, rfl⟩
      · exact e
      · exact (notLast _ _ _ wait).elim
    subst loc
    refine Tri.succ ?_
    unfold loadArg
    refine Tri.nested 1 ?_
    have gone : Gone S.store p := ⟨own, _, wait, r, .inl rfl, lacks⟩
    have run : Tri false T (fun n => do pure (Arg.value (← loadOperand prog n env (.loc r)))) S
        (fun a S' => Yields S.store p a ∧ S' = S) (Stopped S (Gone S.store p)) := by
      obtain ⟨K, h⟩ := detMissing (prog := prog) (env := env) (T := T) gone rfl lacks
      exact .inr ⟨K, fun N D hN hD => (h N D hN hD).bind⟩
    cases own with
    | true => cases wait; exact run
    | false =>
      rcases wait with rfl | ⟨w, -, e⟩
      · exact run
      · cases e

end MojoGrimoire.Soundness.Ended
