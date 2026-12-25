import MojoGrimoireProofs.Soundness.Ended.Operands

/-!
The arguments that a call passes, once its operands are read: the cells of `mut`
arguments and the values of the others.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]

/-- What the check reads of the owned arguments, and of the others. -/
def ownLate (ls : List (Bool × Option Late)) : List (Option Late) := ls.map fun (own, l) => if own then l else none

@[inherit_doc ownLate]
def otherLate (ls : List (Bool × Option Late)) : List (Option Late) := ls.map fun (own, l) => if own then none else l

theorem loads_cons (l : Option Late) (ls : List (Option Late)) (h : Held) :
    loads (l :: ls) h = (afterLoad l h).bind (loads ls) := by
  cases l <;> rfl

theorem Pair.ranks {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) :
    o.rank = 2 ∧ O.rank = 2 ∧ (l = none → o.copyRank = 2) ∧ (l ≠ none → o.copyRank = 1) ∧
      (O.copyRank = 1 ∨ O.copyRank = 2) := by
  cases l with
  | none => obtain ⟨w, f, rfl, rfl | ⟨r, rfl, -⟩⟩ := p <;> simp [Operand.rank, Operand.copyRank]
  | some l => obtain ⟨b, r, -, -, rfl, rfl | ⟨rfl, -⟩⟩ := p <;> simp [Operand.rank, Operand.copyRank]

theorem Waits.rank {q : Pending} {o : Operand} (w : Waits false q o) (r : o.rank = 2) : q.rank = 2 := by
  rcases w with rfl | ⟨w, rfl, rfl⟩
  · exact r
  · rfl

theorem Waits.rankOwn {q : Pending} {o : Operand} (w : Waits true q o) : q.rank = o.copyRank := by
  cases w; rfl

theorem Args.ranks {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) :
    (∀ q ∈ qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2) ∧
      ∀ q ∈ Qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2 := by
  induction a with
  | nil => simp
  | struct _ _ _ _ ih => exact ⟨by simpa [Pending.rank] using ih.1, by simpa [Pending.rank] using ih.2⟩
  | place _ _ _ _ _ ih => exact ⟨by simpa [Pending.rank] using ih.1, by simpa [Pending.rank] using ih.2⟩
  | @value _ prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
    obtain ⟨r, r', c, c', C⟩ := p.ranks
    simp only [List.mem_cons, forall_eq_or_imp]
    cases own : prm.conv == .owned <;> rw [own] at w w'
    · exact ⟨⟨.inr (w.rank r), ih.1⟩, .inr (w'.rank r'), ih.2⟩
    · rw [w.rankOwn, w'.rankOwn]
      refine ⟨⟨?_, ih.1⟩, C.imp (⟨·, O, w'⟩) id, ih.2⟩
      by_cases e : l = none
      · exact .inr (c e)
      · exact .inl ⟨c' e, o, w⟩

theorem Args.walkOwn {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h'' env k ps ls ms qs Qs) : ∀ {h h'}, loads (ownLate ls) h = some h' →
      Walk (Step s S env) (Pending.rank · == 1) qs h h' := by
  induction a with
  | nil => intro h h' k; cases k; exact .nil
  | struct _ _ _ _ ih => intro h h' k; exact .skip rfl (ih k)
  | place _ _ _ _ _ ih => intro h h' k; exact .skip rfl (ih k)
  | @value _ prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
    intro h h' k
    simp only [ownLate, List.map_cons, loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    obtain ⟨r, -, c, c', -⟩ := p.ranks
    cases own : prm.conv == .owned <;> rw [own] at w w' k
    · cases k
      exact .skip (by simp [w.rank r]) (ih k')
    · by_cases e : l = none
      · subst e; cases k
        exact .skip (by simp [w.rankOwn, c]) (ih k')
      · exact .step (by simp [w.rankOwn, c' e]) (.inr ⟨true, o, O, l, _, w, p, k⟩) (ih k')

theorem Args.walkOther {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h'' env k ps ls ms qs Qs) : ∀ {h h'}, loads (otherLate ls) h = some h' →
      Walk (Step s S env) (Pending.rank · == 2) qs h h' := by
  induction a with
  | nil => intro h h' k; cases k; exact .nil
  | struct _ _ b _ ih => intro h h' k; exact .step rfl (.inl ⟨⟨_, rfl, b.fixed⟩, rfl⟩) (ih k)
  | place _ _ _ _ _ ih => intro h h' k; exact .step rfl (.inl ⟨⟨_, rfl, .inl ⟨_, rfl⟩⟩, rfl⟩) (ih k)
  | @value _ prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
    intro h h' k
    simp only [otherLate, List.map_cons, loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    obtain ⟨r, -, c, c', -⟩ := p.ranks
    cases own : prm.conv == .owned <;> rw [own] at w w' k
    · exact .step (by simp [w.rank r]) (.inr ⟨false, o, O, l, _, w, p, k⟩) (ih k')
    · cases k
      by_cases e : l = none
      · subst e
        exact .step (by simp [w.rankOwn, c]) (.inr ⟨true, o, O, none, _, w, p, rfl⟩) (ih k')
      · exact .skip (by simp [w.rankOwn, c' e]) (ih k')

theorem Each.imp {α β : Type} {G G' : α → β → Prop} {xs : List α} {ys : List β} (e : Each G xs ys)
    (imp : ∀ x ∈ xs, ∀ y, G x y → G' x y) : Each G' xs ys := by
  induction e with
  | nil => exact .nil
  | cons g _ ih => exact .cons (imp _ (.head _) _ g) (ih fun x hx => imp x (.tail _ hx))

theorem Each.unique {α β : Type} {G : α → β → Prop} {xs : List α} (one : ∀ x ∈ xs, ∀ y z, G x y → G x z → y = z) :
    ∀ {ys zs : List β}, Each G xs ys → Each G xs zs → ys = zs := by
  induction xs with
  | nil => intro _ _ a b; cases a; cases b; rfl
  | cons x xs ih =>
    intro _ _ a b
    cases a with | cons g a => cases b with | cons g' b =>
    rw [one x (.head _) _ _ g g', ih (fun x hx => one x (.tail _ hx)) a b]

theorem Gives.unique {S : Array Value} {o : Operand} {w w' : Value} (a : Gives S o w) (b : Gives S o w') : w = w' := by
  rcases a with rfl | ⟨r, rfl | ⟨ds, rfl⟩, a⟩ <;> rcases b with b | ⟨r', b | ⟨ds', b⟩, b'⟩ <;> cases b
  · rfl
  · exact a.unique b'
  · exact a.unique b'

theorem Gives.not {S : Array Value} {o : Operand} {w : Value} (a : Gives S o w) (b : Missing S o) : False := by
  obtain ⟨r, e, b⟩ := b
  rcases a with rfl | ⟨r', rfl | ⟨ds, rfl⟩, a⟩ <;> rcases e with e | ⟨_, e⟩ <;> cases e <;> exact a.not b

theorem Waits.unique {own own' : Bool} {q : Pending} {o o' : Operand} (a : Waits own q o) (b : Waits own' q o') : o = o' := by
  cases own <;> cases own'
  · rcases a with rfl | ⟨_, rfl, rfl⟩ <;> rcases b with e | ⟨_, e, e'⟩ <;> cases e
    · rfl
    · rw [e']
  · rcases a with rfl | ⟨_, rfl, rfl⟩ <;> cases b
  · cases a; rcases b with e | ⟨_, e, -⟩ <;> cases e
  · cases a; cases b; rfl

theorem Waits.noFixed {own : Bool} {a : Arg} {o : Operand} (w : Waits own (.arg a) o) (is : Fixed a) : False := by
  cases own
  · rcases w with e | ⟨_, e, -⟩ <;> cases e
    rcases is with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · cases w

theorem Yields.value {S : Array Value} {own : Bool} {q : Pending} {o : Operand} {a : Arg} (y : Yields S q a)
    (w : Waits own q o) : ∃ v, a = .value v ∧ Flat v ∧ Gives S o v := by
  rcases y with ⟨rfl, is⟩ | ⟨own', o', v, wait, rfl, f, y⟩
  · exact (w.noFixed is).elim
  · cases wait.unique w; exact ⟨v, rfl, f, y⟩

theorem Yields.unique {S : Array Value} {p : Pending} {a b : Arg} (x : Yields S p a) (y : Yields S p b) : a = b := by
  rcases x with ⟨rfl, is⟩ | ⟨own, o, w, wait, rfl, -, x⟩
  · rcases y with ⟨e, -⟩ | ⟨own', o', w', wait', rfl, -, y⟩
    · cases e; rfl
    · exact (wait'.noFixed is).elim
  · obtain ⟨v, rfl, -, g⟩ := y.value wait
    rw [Gives.unique x g]

theorem Yields.not {S : Array Value} {p : Pending} {a : Arg} (x : Yields S p a) (y : Gone S p) : False := by
  obtain ⟨own, o, wait, m⟩ := y
  obtain ⟨v, -, -, g⟩ := x.value wait
  exact g.not m

/-- The arguments that both runs give the parameters. -/
inductive Given (q : Program) (s S : Array Value) (env : Env) : Nat → List Param → List Name → List Arg → Prop
  | nil {k : Nat} : Given q s S env k [] [] []
  | struct {k k' : Nat} {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {a : Arg} {r : Ref} {t : Parts} :
      Ended.param q prm = some { full := false, parts := some t } → Lent s S t r → Borrows env k r a k' → Given q s S env k' ps ms as →
      Given q s S env k (prm :: ps) ms (a :: as)
  | place {k : Nat} {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {x : Name} {b : Binding} :
      prm.conv = .mutable → env.lookup x = some b → b.ref.path = [] → x ≠ "$frame" → Given q s S env k ps ms as →
      Given q s S env k (prm :: ps) (x :: ms) (.place b.ref :: as)
  | value {k : Nat} {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {w : Value} :
      prm.conv ≠ .mutable ∧ scalarParam prm = true → Flat w → Given q s S env k ps ms as → Given q s S env k (prm :: ps) ms (.value w :: as)
  | copied {k : Nat} {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {w : Value} {t : Parts} :
      Ended.param q prm = some { full := false, parts := some t } → isStruct w = true → Fits t w → Given q s S env k ps ms as →
      Given q s S env k (prm :: ps) ms (.value w :: as)

theorem Given.grown {q : Program} {k : Nat} {s S s' S' : Array Value} {ps : List Param} {ms : List Name} {as : List Arg}
    (g : Given q s S env k ps ms as) (a : Grown s s') (b : Grown S S') : Given q s' S' env k ps ms as := by
  induction g with
  | nil => exact .nil
  | struct p l c _ ih => exact .struct p (l.grown a b) c ih
  | place c d e f _ ih => exact .place c d e f ih
  | value c d _ ih => exact .value c d ih
  | copied p i f _ ih => exact .copied p i f ih

theorem Args.given {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) : ∀ {as : List Arg}, Each (Yields S) qs as →
      Given q s S env k ps ms as ∧ Each (Yields S) Qs as := by
  induction a with
  | nil => intro as e; cases e; exact ⟨.nil, .nil⟩
  | struct p l b _ ih =>
    intro as e
    cases e with | cons y e =>
    have e' := Yields.unique y (.inl ⟨rfl, b.fixed⟩)
    subst e'
    exact ⟨.struct p l b (ih e).1, .cons (.inl ⟨rfl, b.fixed⟩) (ih e).2⟩
  | @place _ _ _ _ _ _ _ _ b m l p n _ ih =>
    intro as e
    cases e with | cons y e =>
    have e' := Yields.unique y (.inl ⟨rfl, .inl ⟨b.ref, rfl⟩⟩)
    subst e'
    exact ⟨.place m l p n (ih e).1, .cons (.inl ⟨rfl, .inl ⟨_, rfl⟩⟩) (ih e).2⟩
  | @value _ prm _ _ _ _ _ l q Q o O m w w' p _ ih =>
    intro as e
    cases e with | @cons _ a _ _ y e =>
    obtain ⟨v, rfl, f, g⟩ := y.value w
    exact ⟨.value m f (ih e).1, .cons (.inr ⟨_, O, v, w', rfl, f, p.gives.1 g⟩) (ih e).2⟩

theorem Args.notLast {q : Program} {k : Nat} {s S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args q s S h env k ps ls ms qs Qs) :
    ∀ Q ∈ Qs, ∀ own r ds, ¬ Waits own Q (.last r ds) := by
  induction a with
  | nil => simp
  | struct _ _ b _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun own r ds w => w.noFixed b.fixed, ih⟩
  | place _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun own r ds w => w.noFixed (.inl ⟨_, rfl⟩), ih⟩
  | value _ _ w p _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun own r ds w' => ?_, ih⟩
    · cases w.unique w'
      revert p
      generalize (‹Option Late› : Option Late) = l
      intro p
      cases l with
      | none => obtain ⟨_, _, _, e | ⟨_, e, _⟩⟩ := p <;> cases e
      | some l => obtain ⟨_, _, _, _, e, _⟩ := p; cases e

theorem Walk.mem {α σ : Type} {St' : σ → α → σ → Prop} {on : α → Bool} {xs ys : List α} {i j : σ} (w : Walk St' on xs i j)
    (sub : ∀ x ∈ xs, x ∈ ys) : Walk (fun i x j => x ∈ ys ∧ St' i x j) on xs i j := by
  induction w with
  | nil => exact .nil
  | skip off _ ih => exact .skip off (ih fun x hx => sub x (.tail _ hx))
  | step yes st _ ih => exact .step yes ⟨sub _ (.head _), st⟩ (ih fun x hx => sub x (.tail _ hx))

/-- Reading arguments of the first two ranks, by whichever of the two functions reads them. -/
theorem Tri.loadPending {own : Bool} {σ : Type} {St' : σ → Pending → σ → Prop} {J : σ → St → Prop}
    {G : Pending → Arg → Prop} {load : Nat → Pending → EvalM Arg} {destroy : Nat → Value → EvalM Unit}
    {call : Nat → GetterCall} {qs : List Pending}
    {E : Machine → Prop} (each : ∀ x ∈ qs, ∀ i j s, St' i x j → J i s → Tri own t (fun N => load N x) s (fun y s' => G x y ∧ J j s') E)
    (ranks : ∀ q ∈ qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2)
    {i j k : σ} (first : Walk St' (Pending.rank · == 1) qs i j) (second : Walk St' (Pending.rank · == 2) qs j k)
    (start : J i s) : Tri own t (fun N => loadPending (load N) (destroy N) qs [] (call N)) s (fun ys s' => Each G qs ys ∧ J k s') E := by
  replace each := fun x i j s (st : x ∈ qs ∧ St' i x j) => each x st.1 i j s st.2
  have walk := first
  replace first := first.mem (ys := qs) fun _ h => h
  replace second := second.mem (ys := qs) fun _ h => h
  unfold Interp.loadPending
  simp only []
  split
  · refine Tri.loadOrRelease (Step := fun i x j => x ∈ qs ∧ St' i x j) each (fun q hq => (ranks q hq).imp (·.1) id) ?_ first second start
    intro q hq r
    rcases ranks q hq with ⟨-, o, rfl⟩ | r'
    · exact fun _ => rfl
    · omega
  · rename_i none
    have two : ∀ q ∈ qs, (q.rank == 2) = true := by
      intro q hq
      rcases ranks q hq with ⟨r, -⟩ | r
      · exact (none (List.any_eq_true.mpr ⟨q, hq, by simp [r]⟩)).elim
      · simp [r]
    have skip : i = j := by
      clear second start each ranks first
      induction walk with
      | nil => rfl
      | skip _ _ ih => exact ih (fun h => none (by simp only [List.any_cons, h, Bool.or_true])) fun q hq => two q (.tail _ hq)
      | step on _ _ _ =>
        have := two _ (.head _)
        simp only [beq_iff_eq] at on this
        omega
    subst skip
    unfold loadFirst
    simp only [List.all_eq_true.mpr two, ite_true]
    exact Tri.mapM (Step := fun i x j => x ∈ qs ∧ St' i x j) each qs i k s two second start

end MojoGrimoire.Soundness.Ended
