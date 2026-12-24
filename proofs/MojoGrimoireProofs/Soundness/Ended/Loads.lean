import MojoGrimoireProofs.Soundness.Ended.LoadOrder

/-!
The ends that the explicit run has alone, and the operands that both runs read
late, once every operand is evaluated.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]

/-- The explicit store after ends alone: some cells hold nothing any more. -/
structure Fewer (h h' : Held) (env : Env) (S s s' : Array Value) : Prop where
  scope : Scope s' S h' env
  less : ∀ l ∈ held h' env, l ∈ held h env
  size : s'.size = s.size
  grown : Grown s s'
  cells : ∀ l : Nat, s'[l]? = s[l]? ∨ s'[l]? = some .uninit
  rest : ∀ l, l ∉ held h env → s'[l]? = s[l]?

theorem Fewer.refl {S s : Array Value} (sc : Scope s S h env) : Fewer h h env S s s :=
  ⟨sc, fun _ h => h, rfl, .refl, fun _ => .inl rfl, fun _ _ => rfl⟩

theorem Fewer.trans {S s s' s'' : Array Value} (a : Fewer h h' env S s s') (b : Fewer h' h'' env S s' s'') :
    Fewer h h'' env S s s'' where
  scope := b.scope
  less l hl := a.less l (b.less l hl)
  size := b.size.trans a.size
  grown := a.grown.trans b.grown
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
    · rw [e] at hv; cases hv; exact fun _ => .inl rfl
  right := g.right

omit [NoCopies prog] in
theorem ownPlaceRef {b : Binding} {x : Name} (k : env.lookup x = some b) (n : Nat) :
    Own t (placeRef prog n env (.var x)) s fun r s' => r = b.ref ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [placeRef, placePart, lookupVar, k]
    exact Own.nested 1 (.pure ⟨rfl, rfl⟩)

omit [NoCopies prog] in
theorem detPlaceRef {b : Binding} {x : Name} (k : env.lookup x = some b) :
    Det T (fun n => placeRef prog n env (.var x)) S b.ref S := by
  refine Det.succ ?_
  simp only [placeRef, placePart, lookupVar, k]
  exact Det.nested 1 (Det.pure )

omit [NoCopies prog] in
theorem ownPlaceResult {b : Binding} {x : Name} (k : env.lookup x = some b) (n : Nat) :
    Own t (placeResult prog n env (.var x)) s fun r s' => r = .ref b.ref ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [placeResult, placePart, lookupVar, k]
    exact Own.nested 1 (.pure ⟨rfl, rfl⟩)

omit [NoCopies prog] in
theorem detPlaceResult {b : Binding} {x : Name} (k : env.lookup x = some b) :
    Det T (fun n => placeResult prog n env (.var x)) S (.ref b.ref) S := by
  refine Det.succ ?_
  simp only [placeResult, placePart, lookupVar, k]
  exact Det.nested 1 (Det.pure )

theorem read_some {x : Name} (k : Ended.read x h = some h') : h' = h ∧ h.full x = some true := by
  unfold Ended.read at k; split at k
  · cases k; exact ⟨rfl, by simp_all⟩
  · cases k

/-- Whether `x` may be read: it surely holds a value, or is a struct, whose fields do. -/
def Ready (h : Held) (x : Name) : Prop := h.full x = some true ∨ (h.parts x).isSome

theorem reads_some {x : Name} (k : Ended.reads x h = some h') : h' = h ∧ Ready h x := by
  unfold Ended.reads at k; split at k
  · cases k; exact ⟨rfl, .inr (by assumption)⟩
  · exact (read_some k).imp id .inl

theorem Cleared.grown {s s' : Array Value} {l : Nat} (c : Cleared s s' l) (own : Loose s l) : Grown s s' := by
  refine .some (L := (· = l)) (fun k _ h => c.rest k h) fun k e _ => ?_
  subst e
  have ⟨v, e, _⟩ := own
  exact ⟨own, .uninit, c.gone v e, rfl⟩

/-- What the end of the place `p` does in a run (`dropAll`). -/
def dropOne (prog : Program) (n : Nat) (env : Env) (p : Place) : EvalM Unit := do
  let r ← placeRef prog n env p
  unless ← nothingAt prog r do destroyRef r (destroy prog n)

/-- One end of the check. -/
theorem fewer_clear {x : Name} {b : Binding} {st : Array Value} (sc : Scope s.store S.store h env)
    (k : env.lookup x = some b) (hx : x ≠ "$frame") (own : lent b = false) (c : Cleared s.store st b.ref.loc)
    (old : b.ref.loc ∈ held h env ∨ s.store[b.ref.loc]? = some .uninit) :
    Fewer h (Ended.set x false h) env S.store s.store st := by
  have loose := (sc.loose _ (mem_cells (mem_of_lookup k) hx own)).1
  have g := c.grown loose
  obtain ⟨sc', mem⟩ := sc.set k hx own (s' := st) (S' := S.store) false g .refl (by simp) fun l ne hl => by
    obtain ⟨v, f, a, b⟩ := sc.same l hl
    exact ⟨v, f, by rw [c.rest l ne]; exact a, b⟩
  have gone : st[b.ref.loc]? = some .uninit := by
    obtain ⟨v, hv, -⟩ := loose
    exact c.gone v hv
  refine ⟨sc', fun l hl => ?_, c.size, g, fun l => ?_, fun l hl => ?_⟩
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

omit [NoCopies prog] in
theorem ownDrop (sc : Scope s.store S.store h env) {p : Place} (k : Ended.drop h p = some h') (n : Nat) :
    Own t (dropOne prog n env p) s fun _ s' =>
      Fewer h h' env S.store s.store s'.store := by
  cases p with
  | var x =>
    simp only [Ended.drop, Option.map_eq_some_iff] at k
    obtain ⟨g, k, rfl⟩ := k
    obtain ⟨rfl, k⟩ := read_some k
    obtain ⟨b, look, path, -, mem, hc, hx⟩ := sc.lookup k
    refine (ownPlaceRef look n).and fun r st eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    have eq : st = s.store := congrArg St.store eq
    subst eq
    obtain ⟨v, f, a, -⟩ := sc.same _ (hc rfl)
    refine (sureSomething path a prog).own.and fun _ st eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    have eq : st = s.store := congrArg St.store eq
    subst eq
    simp only [Bool.false_eq_true, ite_false]
    exact (ownDestroyRef path a prog n false (.inl f.1)).weaken fun _ s' c =>
      fewer_clear sc look hx (sc.owns k look) c (.inl (hc rfl))
  | _ => cases k

omit [NoCopies prog] in
/-- The ends of the check, in turn. -/
theorem ownDrops (n : Nat) : ∀ {ps : List Place} {s : St} {h : Held}, Scope s.store S.store h env →
    Ended.drops ps h = some h' →
    Own t (ps.forM (dropOne prog n env)) s fun _ s' =>
      Fewer h h' env S.store s.store s'.store
  | [], s, h, sc, k => by
    simp only [Ended.drops, List.foldlM_nil, Option.pure_def, Option.some.injEq] at k
    subst k
    exact .pure (.refl sc)
  | p :: ps, s, h, sc, k => by
    simp only [Ended.drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    change Own t (dropOne prog n env p >>= fun _ => ps.forM _) s _
    refine (ownDrop sc k n).and fun _ st f => ?_
    exact (ownDrops n (s := { s with store := st }) f.scope k').weaken fun _ s' f' => f.trans f'

omit [NoCopies prog] in
theorem ownDropAll (sc : Scope s.store S.store h env) {ps : List Place} (k : Ended.drops ps h = some h') (n : Nat) :
    Own t (dropAll prog n env ps) s fun _ s' => Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n => simp only [dropAll]; exact (Own.nested 1 (ownDrops n sc k))

omit [NoCopies prog] in
theorem detDropNone : Det T (fun n => dropAll prog n env []) S () S := by
  refine Det.succ ?_
  simp only [dropAll]
  exact Det.nested 1 (Det.pure )

/-! # Operands -/

/-- What an operand of the run without ends gives when it is read. -/
def Readable (S : Array Value) (O : Operand) (w : Value) : Prop :=
  Flat w ∧ (O = .val w ∨ ∃ r, O = .loc r ∧ Has S r w)

/-- An operand is an element that its list no longer has. -/
def Missing (S : Array Value) (o : Operand) : Prop := ∃ r, (o = .loc r ∨ ∃ ds, o = .last r ds) ∧ Lacks S r

/-- What a run leaves that fails when it reads. -/
def Stopped (s : St) (is : Prop) (m : Machine) : Prop := is ∧ m.output = s.output ∧ m.system = s.system

/-- The place `r` is the variable of `b`, or an element of it, or a field of a struct that both runs borrow. -/
def Leads (s S : Array Value) (b : Binding) (r : Ref) : Prop :=
  b.ref.path = [] ∧ lent b = false ∧ Within r b ∨ Lent s S (.leaf true) r

theorem Leads.grown {s S s' S' : Array Value} {b : Binding} {r : Ref} (h : Leads s S b r) (g : Grown s s') (G : Grown S S') :
    Leads s' S' b r := h.imp id (·.grown g G)

/-- What a place of the variable `x` is in both runs, once the check says that it may be read. -/
theorem Leads.cases {s S : Array Value} {x : Name} {b : Binding} {r : Ref} (is : Leads s S b r) (sc : Scope s S h env)
    (look : env.lookup x = some b) (k : Ready h x) :
    s[r.loc]? = S[r.loc]? ∧ ((∃ w, Has S r w ∧ Flat w) ∨ Lacks S r) := by
  rcases is with ⟨path, own, within⟩ | ⟨v, w, a, a', -, part, fits⟩
  · have k : h.full x = some true := by
      rcases k with k | k
      · exact k
      · obtain ⟨t, k⟩ := Option.isSome_iff_exists.mp k
        obtain ⟨b', look', -, is, -⟩ := sc.struct k
        rw [look] at look'; cases look'
        rw [is] at own; cases own
    obtain ⟨b', look', -, -, -, hc, -⟩ := sc.lookup k
    rw [look] at look'; cases look'
    obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
    exact ⟨by rw [within.1, a, a'], within.cases f.1 a'⟩
  · exact ⟨a.trans a'.symm, .inl ⟨w, ⟨v, a', part⟩, (by simpa [Fits] using fits : Kept w).1⟩⟩

/-- The two runs find an operand: the explicit one has its value, which nothing changes until the other reads
it, or both have the place, a variable or a part of one, that both read later. -/
def Pair (s S : Array Value) (h : Held) (env : Env) (l : Option Late) (o O : Operand) : Prop :=
  match l with
  | none => ∃ w, Flat w ∧ o = .val w ∧
    (O = .val w ∨ ∃ r, O = .loc r ∧ Has S r w ∧ r.loc ∉ held h env ∧ r.loc < S.size)
  | some l => ∃ b r, env.lookup l.name = some b ∧ Leads s S b r ∧ O = .loc r ∧
    (o = .last r l.ends ∨ o = .loc r ∧ l.ends = [])

theorem detLoad {O : Operand} {w : Value} (r : Readable S.store O w) :
    Det T (fun n => loadOperand prog n env O) S w S := by
  refine Det.succ ?_
  obtain ⟨f, rfl | ⟨r, rfl, has⟩⟩ := r
  · simp only [loadOperand]; exact Det.nested 1 (Det.pure )
  · simp only [loadOperand]
    refine Det.nested 1 ((has.read f true).det.bind ?_)
    exact detCopied w prog

omit [NoCopies prog] in
/-- Reading an element that is gone. -/
theorem Lacks.load {r : Ref} (l : Lacks S.store r) (n D : Nat) (d : 1 ≤ D) :
    Fails (loadOperand prog (n + 1) env (.loc r)) (S.at T D) (Stopped S True) := by
  unfold Fails
  simp only [loadOperand]
  rw [run_nested d, runReadBind, l.read]
  exact ⟨_, rfl, trivial, rfl, rfl⟩

omit [NoCopies prog] in
theorem detMissing {O : Operand} {is : Prop} (yes : is) {r : Ref} (e : O = .loc r) (l : Lacks S.store r) :
    ∃ K, ∀ N D, K ≤ N → K ≤ D → Fails (loadOperand prog N env O) (S.at T D) (Stopped S is) := by
  subst e
  refine ⟨1, fun N D hN hD => ?_⟩
  have := (l.load (prog := prog) (env := env) (T := T) (N - 1) D hD).imp (E' := Stopped S is) fun _ h => ⟨yes, h.2⟩
  rwa [Nat.sub_add_cancel hN] at this

/-- What reading a late operand does. -/
def afterLoad (l : Option Late) (h : Held) : Option Held := match l with | none => some h | some l => l.load h

/-- The explicit run reads an operand, or finds that its list no longer has it. -/
theorem triLoad {l : Option Late} {o O : Operand} {g : Held} (sc : Scope s.store S.store h env)
    (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Tri true t (fun _ => loadOperand prog n env o) s (fun w s' =>
      (Readable S.store O w ∧ Fewer h h' env S.store s.store s'.store) ∧ ∃ st, s' = { s with store := st })
      (Stopped s (Missing S.store O)) := by
  cases n with
  | zero => exact fun _ _ => .inl ⟨_, rfl⟩
  | succ n =>
  cases l with
  | none =>
    obtain ⟨w, f, rfl, r⟩ := p
    cases k
    simp only [loadOperand]
    refine (Own.nested 1 (.pure (P := fun w s' => Readable S.store O w ∧ Fewer h h env S.store s.store s'.store)
      ⟨⟨f, ?_⟩, .refl sc⟩)).tri
    rcases r with r | ⟨r, a, b, -⟩
    · exact .inl r
    · exact .inr ⟨r, a, b⟩
  | some l =>
    obtain ⟨b, r, look, leads, rfl, o'⟩ := p
    simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨_, k, k'⟩ := k
    obtain ⟨rfl, k⟩ := reads_some k
    obtain ⟨same, now⟩ := leads.cases sc look k
    rcases now with ⟨w, has, fw⟩ | lacks
    · have loc (n : Nat) : Own t (loadOperand prog n env (.loc r)) s fun w' s' => w' = w ∧ s' = s := by
        cases n with
        | zero => exact Own.fuel
        | succ n =>
          simp only [loadOperand]
          refine Own.nested 1 (P := fun w' s' => w' = w ∧ s' = s) ?_
          refine ((has.cell same).read fw true).own.and fun w st eq => ?_
          obtain ⟨rfl, eq⟩ := eq
          exact (sureCopied _ _ _ _).own.weaken fun _ _ ⟨e, e'⟩ => ⟨e, e'.trans eq⟩
      have readable : Readable S.store (.loc r) w := ⟨fw, .inr ⟨_, rfl, has⟩⟩
      rcases o' with rfl | ⟨rfl, e⟩
      · simp only [loadOperand]
        refine (Own.nested 1 (P := fun w s' => Readable S.store (.loc r) w ∧ Fewer _ h' env S.store s.store s'.store) ?_).tri
        rw [seqLeft_eq_bind]
        refine (loc n).and fun w st eq => ?_
        obtain ⟨rfl, eq⟩ := eq
        have eq : st = s.store := congrArg St.store eq
        subst eq
        refine (ownDropAll sc k' n).and fun _ st f => ?_
        exact .pure ⟨readable, f⟩
      · rw [e] at k'
        simp only [Ended.drops, List.foldlM_nil, Option.pure_def, Option.some.injEq] at k'
        subst k'
        exact ((loc (n + 1)).weaken (P' := fun w s' => Readable S.store (.loc r) w ∧ Fewer _ _ env S.store s.store s'.store)
          fun w s' ⟨e, e'⟩ => by subst e; subst e'; exact ⟨readable, .refl sc⟩).tri
    · have gone (n D : Nat) : (∃ m, (loadOperand prog n env (.loc r)).solo (s.at t D) = (.error (.error .outOfFuel), m)) ∨
          Fails (loadOperand prog n env (.loc r)) (s.at t D) (Stopped s (Missing S.store (.loc r))) := by
        cases n with
        | zero => exact .inl ⟨_, rfl⟩
        | succ n =>
          by_cases d : 1 ≤ D
          · exact .inr (((lacks.cell same).load n D d).imp fun _ h => ⟨⟨r, .inl rfl, lacks⟩, h.2⟩)
          · simp only [loadOperand]
            rw [runReadNested, ite_eq_left (by change D < 1; omega)]
            exact .inl ⟨_, rfl⟩
      intro _ D
      rcases o' with rfl | ⟨rfl, e⟩
      · by_cases d : 1 ≤ D
        · simp only [loadOperand, seqLeft_eq_bind]
          unfold Fails
          rw [run_nested d, runReadBind]
          rcases gone n (D - 1) with ⟨m, e⟩ | ⟨m, e, h⟩
          · exact .inl ⟨m, by rw [e]⟩
          · exact .inr (.inr ⟨m, by rw [e], h⟩)
        · simp only [loadOperand]
          rw [runReadNested, ite_eq_left (by change D < 1; omega)]
          exact .inl ⟨_, rfl⟩
      · exact (gone (n + 1) D).imp id .inr

theorem Readable.unique {S : Array Value} {O : Operand} {w w' : Value} (a : Readable S O w) (b : Readable S O w') : w = w' := by
  obtain ⟨-, rfl | ⟨r, rfl, a⟩⟩ := a <;> obtain ⟨-, b | ⟨r', b, b'⟩⟩ := b <;> cases b
  · rfl
  · exact a.unique b'

theorem Readable.not {S : Array Value} {O : Operand} {w : Value} (a : Readable S O w) (b : Missing S O) : False := by
  obtain ⟨r, e, b⟩ := b
  obtain ⟨-, rfl | ⟨r', rfl, a⟩⟩ := a <;> rcases e with e | ⟨_, e⟩ <;> cases e
  exact a.not b

/-- The other run reads the same operand, or fails too. -/
theorem triRight {l : Option Late} {o O : Operand} {g : Held} (sc : Scope s.store S.store h env)
    (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') :
    Tri false T (fun n => loadOperand prog n env O) S (fun w S' => Readable S.store O w ∧ S' = S) (Stopped S (Missing S.store O)) := by
  have known : (∃ w, Readable S.store O w) ∨ ∃ r, O = .loc r ∧ Lacks S.store r := by
    cases l with
    | none =>
      obtain ⟨w, f, -, r⟩ := p
      exact .inl ⟨w, f, r.imp id fun ⟨r, a, b, _⟩ => ⟨r, a, b⟩⟩
    | some l =>
      obtain ⟨b, r, look, leads, rfl, -⟩ := p
      simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨_, k, -⟩ := k
      obtain ⟨rfl, k⟩ := reads_some k
      exact (leads.cases sc look k).2.imp (fun ⟨w, a, b⟩ => ⟨w, b, .inr ⟨r, rfl, a⟩⟩) fun a => ⟨r, rfl, a⟩
  rcases known with ⟨w, r⟩ | ⟨r, e, lacks⟩
  · exact (detLoad r).tri.weaken fun _ _ ⟨e, e'⟩ => ⟨e ▸ r, e'⟩
  · exact .inr (detMissing ⟨r, .inl e, lacks⟩ e lacks)

/-- Both runs read an operand. -/
theorem simLoad {q q' : Program} [NoCopies q] [NoCopies q'] {l : Option Late} {o O : Operand} {g : Held} (good : Good s S)
    (sc : Scope s.store S.store h env) (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Sim t T (loadOperand q n env o) (fun N => loadOperand q' N env O) s S fun v w s' S' =>
      v = w ∧ Flat v ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  refine Sim.tri (triLoad sc p k n) (triRight sc p k) ?_ (fun _ _ _ a b => a.1.1.not b.1) (fun _ _ _ a b => a.1.not b.1)
    fun m M a b => ⟨a.2.1.trans (good.output.trans b.2.1.symm), a.2.2.trans (good.system.trans b.2.2.symm)⟩
  rintro v _ w _ ⟨⟨r, f⟩, st, rfl⟩ ⟨r', rfl⟩
  exact ⟨f.good good rfl rfl, r.unique r', r.1, rfl, f⟩

end MojoGrimoire.Soundness.Ended
