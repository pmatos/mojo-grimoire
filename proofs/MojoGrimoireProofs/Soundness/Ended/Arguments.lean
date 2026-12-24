import MojoGrimoireProofs.Soundness.Ended.Operands

/-!
The arguments that a call passes, once its operands are read: the cells of `mut`
arguments and the values of the others.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program}

/-- What the check reads of the owned arguments, and of the others. -/
def ownLate (ls : List (Bool × Option Late)) : List (Option Late) := ls.map fun (own, l) => if own then l else none

@[inherit_doc ownLate]
def otherLate (ls : List (Bool × Option Late)) : List (Option Late) := ls.map fun (own, l) => if own then none else l

theorem loads_cons (l : Option Late) (ls : List (Option Late)) (h : Held) :
    loads (l :: ls) h = (afterLoad l h).bind (loads ls) := by
  cases l <;> rfl

theorem Pair.ranks {S : Array Value} {l : Option Late} {o O : Operand} (p : Pair S h env l o O) :
    o.rank = 2 ∧ O.rank = 2 ∧ (l = none → o.copyRank = 2) ∧ (l ≠ none → o.copyRank = 1) ∧
      (O.copyRank = 1 ∨ O.copyRank = 2) := by
  cases l with
  | none => obtain ⟨w, f, rfl, rfl | ⟨r, rfl, -⟩⟩ := p <;> simp [Operand.rank, Operand.copyRank]
  | some l => obtain ⟨b, -, -, rfl, rfl | ⟨rfl, -⟩⟩ := p <;> simp [Operand.rank, Operand.copyRank]

theorem Waits.rank {q : Pending} {o : Operand} (w : Waits false q o) (r : o.rank = 2) : q.rank = 2 := by
  rcases w with rfl | ⟨w, rfl, rfl⟩
  · exact r
  · rfl

theorem Waits.rankOwn {q : Pending} {o : Operand} (w : Waits true q o) : q.rank = o.copyRank := by cases w; rfl

theorem Args.ranks {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h env ps ls ms qs Qs) :
    (∀ q ∈ qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2) ∧
      ∀ q ∈ Qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2 := by
  induction a with
  | nil => simp
  | place _ _ _ _ _ ih => exact ⟨by simpa [Pending.rank] using ih.1, by simpa [Pending.rank] using ih.2⟩
  | @value prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
    obtain ⟨r, r', c, c', C⟩ := p.ranks
    simp only [List.mem_cons, forall_eq_or_imp]
    cases own : prm.conv == .owned <;> rw [own] at w w'
    · exact ⟨⟨.inr (w.rank r), ih.1⟩, .inr (w'.rank r'), ih.2⟩
    · rw [w.rankOwn, w'.rankOwn]
      refine ⟨⟨?_, ih.1⟩, C.imp (⟨·, O, w'⟩) id, ih.2⟩
      by_cases e : l = none
      · exact .inr (c e)
      · exact .inl ⟨c' e, o, w⟩

theorem Args.walkOwn {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h'' env ps ls ms qs Qs) : ∀ {h h'}, loads (ownLate ls) h = some h' →
      Walk (Step S env) (Pending.rank · == 1) qs h h' := by
  induction a with
  | nil => intro h h' k; cases k; exact .nil
  | place _ _ _ _ _ ih => intro h h' k; exact .skip rfl (ih k)
  | @value prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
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

theorem Args.walkOther {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h'' env ps ls ms qs Qs) : ∀ {h h'}, loads (otherLate ls) h = some h' →
      Walk (Step S env) (Pending.rank · == 2) qs h h' := by
  induction a with
  | nil => intro h h' k; cases k; exact .nil
  | place _ _ _ _ _ ih => intro h h' k; exact .step rfl (.inl ⟨⟨_, rfl⟩, rfl⟩) (ih k)
  | @value prm _ _ _ _ _ l q Q o O _ w w' p _ ih =>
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

/-- The value that the operand `o` gives, read from the store `S`. -/
def Gives (S : Array Value) (o : Operand) (w : Value) : Prop :=
  o = .val w ∨ ∃ r, (o = .loc r ∨ ∃ ds, o = .last r ds) ∧ r.path = [] ∧ S[r.loc]? = some w

theorem Gives.unique {S : Array Value} {o : Operand} {w w' : Value} (a : Gives S o w) (b : Gives S o w') : w = w' := by
  rcases a with rfl | ⟨r, rfl | ⟨ds, rfl⟩, -, a⟩ <;> rcases b with b | ⟨r', b | ⟨ds', b⟩, -, b'⟩ <;> cases b
  · rfl
  · rw [a] at b'; cases b'; rfl
  · rw [a] at b'; cases b'; rfl

theorem Waits.unique {own own' : Bool} {q : Pending} {o o' : Operand} (a : Waits own q o) (b : Waits own' q o') : o = o' := by
  cases own <;> cases own'
  · rcases a with rfl | ⟨_, rfl, rfl⟩ <;> rcases b with e | ⟨_, e, e'⟩ <;> cases e
    · rfl
    · rw [e']
  · rcases a with rfl | ⟨_, rfl, rfl⟩ <;> cases b
  · cases a; rcases b with e | ⟨_, e, -⟩ <;> cases e
  · cases a; cases b; rfl

theorem Waits.noPlace {own : Bool} {r : Ref} {o : Operand} (a : Waits own (.arg (.place r)) o) : False := by
  cases own
  · rcases a with e | ⟨_, e, -⟩ <;> cases e
  · cases a

theorem Yields.value {S : Array Value} {own : Bool} {q : Pending} {o : Operand} {a : Arg} (y : Yields S q a)
    (w : Waits own q o) : ∃ v, a = .value v ∧ Flat v ∧ Gives S o v := by
  rcases y with ⟨r, rfl, rfl⟩ | ⟨own', o', v, wait, rfl, f, y⟩
  · exact w.noPlace.elim
  · cases wait.unique w; exact ⟨v, rfl, f, y⟩

theorem Yields.unique {S : Array Value} {p : Pending} {a b : Arg} (x : Yields S p a) (y : Yields S p b) : a = b := by
  rcases x with ⟨r, rfl, rfl⟩ | ⟨own, o, w, wait, rfl, -, x⟩
  · rcases y with ⟨r', e, rfl⟩ | ⟨own', o', w', wait', rfl, -, y⟩
    · cases e; rfl
    · exact wait'.noPlace.elim
  · obtain ⟨v, rfl, -, g⟩ := y.value wait
    rw [Gives.unique x g]

theorem Pair.gives {S : Array Value} {l : Option Late} {o O : Operand} {v : Value} (p : Pair S h env l o O)
    (g : Gives S o v) : Gives S O v := by
  cases l with
  | none =>
    obtain ⟨w, f, rfl, r⟩ := p
    have e : v = w := g.unique (.inl rfl)
    subst e
    rcases r with rfl | ⟨r, rfl, a, b, -⟩
    · exact .inl rfl
    · exact .inr ⟨r, .inl rfl, a, b⟩
  | some l =>
    obtain ⟨b, -, path, rfl, o'⟩ := p
    rcases g with rfl | ⟨r, g, -, c⟩
    · rcases o' with e | e
      · cases e
      · cases e.1
    · refine .inr ⟨b.ref, .inl rfl, path, ?_⟩
      rcases o' with rfl | ⟨rfl, -⟩ <;> rcases g with g | ⟨_, g⟩ <;> cases g <;> exact c

/-- The arguments that both runs give the parameters. -/
inductive Given (env : Env) : List Param → List Name → List Arg → Prop
  | nil : Given env [] [] []
  | place {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {x : Name} {b : Binding} :
      prm.conv = .mutable → env.lookup x = some b → b.ref.path = [] → x ≠ "$frame" → Given env ps ms as →
      Given env (prm :: ps) (x :: ms) (.place b.ref :: as)
  | value {prm : Param} {ps : List Param} {ms : List Name} {as : List Arg} {w : Value} :
      prm.conv ≠ .mutable → Flat w → Given env ps ms as → Given env (prm :: ps) ms (.value w :: as)

theorem Args.given {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h env ps ls ms qs Qs) : ∀ {as : List Arg}, Each (Yields S) qs as →
      Given env ps ms as ∧ Each (Yields S) Qs as := by
  induction a with
  | nil => intro as e; cases e; exact ⟨.nil, .nil⟩
  | @place _ _ _ _ _ _ _ b m l p n _ ih =>
    intro as e
    cases e with | cons y e =>
    have e' := Yields.unique y (.inl ⟨b.ref, rfl, rfl⟩)
    subst e'
    exact ⟨.place m l p n (ih e).1, .cons (.inl ⟨_, rfl, rfl⟩) (ih e).2⟩
  | @value prm _ _ _ _ _ l q Q o O m w w' p _ ih =>
    intro as e
    cases e with | @cons _ a _ _ y e =>
    obtain ⟨v, rfl, f, g⟩ := y.value w
    exact ⟨.value m f (ih e).1, .cons (.inr ⟨_, O, v, w', rfl, f, p.gives g⟩) (ih e).2⟩

theorem Args.notLast {S : Array Value} {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name}
    {qs Qs : List Pending} (a : Args S h env ps ls ms qs Qs) :
    ∀ Q ∈ Qs, ∀ own r ds, ¬ Waits own Q (.last r ds) := by
  induction a with
  | nil => simp
  | place _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun own r ds w => w.noPlace, ih⟩
  | value _ _ w p _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun own r ds w' => ?_, ih⟩
    · cases w.unique w'
      revert p
      generalize (‹Option Late› : Option Late) = l
      intro p
      cases l with
      | none => obtain ⟨_, _, _, e | ⟨_, e, _⟩⟩ := p <;> cases e
      | some l => obtain ⟨_, _, _, e, _⟩ := p; cases e

/-- Reading arguments of the first two ranks, by whichever of the two functions reads them. -/
theorem Tri.loadPending {A : Nat → Prop} {F : Prop} {σ : Type} {St' : σ → Pending → σ → Prop} {J : σ → St → Prop}
    {G : Pending → Arg → Prop} {load : Pending → EvalM Arg} {destroy : Value → EvalM Unit} {call : GetterCall} {qs : List Pending}
    (each : ∀ x i j s, St' i x j → J i s → Tri A F t (load x) s fun y s' => G x y ∧ J j s')
    (ranks : ∀ q ∈ qs, q.rank = 1 ∧ (∃ o, q = .copy o) ∨ q.rank = 2)
    {i j k : σ} (first : Walk St' (Pending.rank · == 1) qs i j) (second : Walk St' (Pending.rank · == 2) qs j k)
    (start : J i s) : Tri A F t (loadPending load destroy qs [] call) s fun ys s' => Each G qs ys ∧ J k s' := by
  unfold Interp.loadPending
  simp only []
  split
  · refine Tri.loadOrRelease each (fun q hq => (ranks q hq).imp (·.1) id) ?_ first second start
    intro q hq r
    rcases ranks q hq with ⟨-, o, rfl⟩ | r'
    · rfl
    · omega
  · rename_i none
    have two : ∀ q ∈ qs, (q.rank == 2) = true := by
      intro q hq
      rcases ranks q hq with ⟨r, -⟩ | r
      · exact (none (List.any_eq_true.mpr ⟨q, hq, by simp [r]⟩)).elim
      · simp [r]
    have skip : i = j := by
      clear second start each ranks
      induction first with
      | nil => rfl
      | skip _ _ ih => exact ih (fun h => none (by simp only [List.any_cons, h, Bool.or_true])) fun q hq => two q (.tail _ hq)
      | step on _ _ _ =>
        have := two _ (.head _)
        simp only [beq_iff_eq] at on this
        omega
    subst skip
    unfold loadFirst
    rw [ite_eq_left_iff.mpr fun h => (h (List.all_eq_true.mpr two)).elim]
    exact Tri.mapM each qs i k s two second start

/-- The explicit run reads its arguments. -/
theorem ownArgs {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending}
    (sc : Scope s.store S.store h env) (a : Args S.store h env ps ls ms qs Qs) (k : loads (ownLate ls) h = some h')
    (k' : loads (otherLate ls) h' = some h'') (n : Nat) :
    Own t 0 (loadArgs prog n env qs) s fun as s' => Each (Yields S.store) qs as ∧ Fewer h h'' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
  unfold loadArgs
  refine Tri.own (Tri.nested 1 (.inl trivial) ?_)
  refine (Tri.loadPending (A := fun _ => True) (J := At S.store env h s) (fun _ _ _ _ st j => ownArg n st j) a.ranks.1
    (a.walkOwn k) (a.walkOther k') ⟨.refl sc, s.store, rfl⟩).weaken ?_
  rintro as s' ⟨e, f, st, rfl⟩
  exact ⟨⟨e, f⟩, st, rfl⟩

/-- The other run reads the same arguments. -/
theorem detArgs {ps : List Param} {ls : List (Bool × Option Late)} {ms : List Name} {qs Qs : List Pending} {as : List Arg}
    (a : Args S.store h env ps ls ms qs Qs) (e : Each (Yields S.store) Qs as) {n : Nat} (hn : 4 ≤ n) :
    Det T 3 (loadArgs prog n env Qs) S as S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold loadArgs
  refine Det.nested 1 (k := 2) (Tri.det ?_)
  have walk (r : Nat) : Walk (fun (_ : Unit) Q (_ : Unit) => (∃ a, Yields S.store Q a) ∧ ∀ own r ds, ¬ Waits own Q (.last r ds))
      (Pending.rank · == r) Qs () () := by
    have last := fun Q hQ => a.notLast Q hQ
    clear a
    induction e with
    | nil => exact .nil
    | @cons Q _ _ _ y _ ih =>
      have rest := ih fun Q hQ => last Q (.tail _ hQ)
      cases on : Q.rank == r
      · exact .skip on rest
      · exact .step on ⟨⟨_, y⟩, last Q (.head _)⟩ rest
  refine (Tri.loadPending (J := fun _ s' => s' = S) (G := Yields S.store) ?_ a.ranks.2
    (walk 1) (walk 2) rfl).weaken ?_
  · rintro Q _ _ _ ⟨⟨a, y⟩, last⟩ rfl
    exact (detArg y last (by omega)).tri.weaken fun b s' ⟨e, e'⟩ => ⟨by rw [e]; exact y, e'⟩
  · intro as' s' ⟨e', eq⟩
    exact ⟨Each.unique (G := Yields S.store) (fun _ _ _ _ x y => x.unique y) e' e, eq⟩

end MojoGrimoire.Soundness.Ended
