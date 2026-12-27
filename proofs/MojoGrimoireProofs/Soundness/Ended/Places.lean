import MojoGrimoireProofs.Soundness.Ended.StructPlaces

/-!
What the proof shows of each evaluator of the interpreter (`ExprOk` and the
others), and where a place leads in both runs: a variable, or an element of a
list once its index is evaluated.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What the proof shows of each evaluator, for the budget `n` of the explicit run. -/
def ExprOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {e : Expr} {s S : St}
  {t T : Thunk (List Name)} (st st' : Bool), expr q h e = some h' → Good s S → Scope s.store S.store h env →
  Sim t T (evalExpr q n env e st) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S (ValQ h h' env s S)

@[inherit_doc ExprOk]
def ResultOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {e : Expr} {s S : St}
  {t T : Thunk (List Name)} (d D st st' : Bool), (d = true → ∀ p, stripExpr e ≠ .place p) → expr q h e = some h' → Good s S → Scope s.store S.store h env →
  Sim t T (evalResult q n env e d st) (fun N => evalResult (stripProgram q) N env (stripExpr e) D st') s S (DropQ d D h h' env s S)

omit [NoCopies q] in
/-- The results of an expression that both runs keep. -/
theorem ResultOk.kept {n : Nat} (Rs : ResultOk q n) {e : Expr} (st st' : Bool) (k : expr q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalResult q n env e false st) (fun N => evalResult (stripProgram q) N env (stripExpr e) false st') s S (RessQ h h' env s S) :=
  (Rs false false st st' nofun k g sc).weaken fun _ _ _ _ _ ⟨_, _, w, e, e', a, b, f, m⟩ =>
    ⟨w, by rw [e, a.2 rfl], by rw [e', b.2 rfl], f, m⟩

@[inherit_doc ExprOk]
def OperandOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {e : Expr} {l : Option Late}
  {s S : St} {t T : Thunk (List Name)}, operand q h e = some (h', l) → Good s S → Scope s.store S.store h env →
  Sim t T (evalOperand q n env e) (fun N => evalOperand (stripProgram q) N env (stripExpr e)) s S (OpQ l h h' env s S)

@[inherit_doc ExprOk]
def LogicOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {op : BinOp} {a b : Expr}
  {pre post : List Place} {s S : St} {t T : Thunk (List Name)}, (op == .and || op == .or) = true →
  logic q h op a b pre post = some h' → Good s S → Scope s.store S.store h env →
  Sim t T (evalLogic q n env (op == .or) a b pre post)
    (fun N => evalLogic (stripProgram q) N env (op == .or) (stripExpr a) (stripExpr b) [] []) s S (ValQ h h' env s S)

/-- What the check says of a call, of a function or of a list's method, with ends around it. -/
def calls (q : Program) (h : Held) (e : Expr) (pre post : List Place) : Option Held := match e with
  | .call f args => call q h f args pre post
  | .method (.var x) m args => method q h x m args pre post
  | _ => none

@[inherit_doc ExprOk]
def CallOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' : Held} {e : Expr}
  {pre early post : List Place} {s S : St} {t T : Thunk (List Name)} (d D : Bool), calls q h e pre (early ++ post) = some h' →
  Good s S → Scope s.store S.store h env →
  Sim t T (evalCall q n env e pre early post d)
    (fun N => evalCall (stripProgram q) N env (stripExpr e) [] [] [] D) s S (DropQ d D h h' env s S)

/-- The value of a list literal of the type `u`, whose elements are the operands `es`. -/
def literalOf (prog : Program) (n : Nat) (env : Env) (u : Option Ty) (es : List Expr) (st : Bool) : EvalM Value := do
  let os ← operandsReleasing env (evalOperand prog n env · st) es
  Interp.literalOf prog n (evaluators prog n env) u os

@[inherit_doc ExprOk]
def LiteralOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h h' h'' : Held} {es : List Expr} {ls : List (Option Late)}
  {s S : St} {t T : Thunk (List Name)} (u u' : Option Ty) (st st' : Bool), written q h es = some (h', ls) → loads ls h' = some h'' →
  Good s S → Scope s.store S.store h env →
  Sim t T (literalOf q n env u es st) (fun N => literalOf (stripProgram q) N env u' (stripExprs es) st') s S (ValQ h h'' env s S)

theorem still_asInt (v : Value) : Still (asInt v) fun _ => True := by
  unfold asInt
  split <;> first | exact .pure trivial | exact .stuck _

/-- Where a place of the variable `x` leads in both runs, and what is there. -/
abbrev Spot (x : Name) (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun a A s' S' =>
  ∃ b r w, env.lookup x = some b ∧ b.ref.path = [] ∧ Within r b ∧ a = .ref r ∧ A = .ref r ∧ Has s'.store r w ∧ Has S'.store r w ∧
    Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

theorem simIndexed (g : Good s S) {b : Binding} (path : b.ref.path = []) (kept : Kept v) (cell : s.store[b.ref.loc]? = some v)
    (cell' : S.store[b.ref.loc]? = some v) (k : Int) :
    Sim t T (indexedRef (.ref b.ref) k) (fun _ => indexedRef (.ref b.ref) k) s S fun a A s' S' =>
      (∃ r w, a = .ref r ∧ A = .ref r ∧ Within r b ∧ v.get r.path = some w ∧ Flat w) ∧ s' = s ∧ S' = S := by
  obtain ⟨res, run, bad, fine⟩ := indexed path kept k
  intro d
  refine ⟨0, ?_⟩
  rw [run t s d cell]
  cases res with
  | error e => exact .hard (bad e rfl) fun N D _ _ => ⟨_, run T S D cell', g.output, g.system⟩
  | ok a =>
    obtain ⟨r, w, e, rest⟩ := fine a rfl
    exact .ok g ⟨⟨r, w, e, e, rest⟩, rfl, rfl⟩ fun N D _ _ => run T S D cell'

omit [NoCopies q] in
/-- Where a variable or an element of one leads. -/
theorem simPlace {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {x : Name} {g : Held} (is : Names q h p x g) (k : g.full x = some true)
    (good : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (placeResult q n env p) (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (Spot x h g env s S) := by
  cases is with
  | var =>
    obtain ⟨b, v, at1, cell⟩ := sc.at1 k
    rw [stripPlace]
    refine Sim.apart (ownPlaceResult at1.look n) (detPlaceResult at1.look) fun a st ⟨e, e'⟩ => ?_
    rw [e']
    exact ⟨good, b, b.ref, v, at1.look, at1.path, ⟨rfl, .inl at1.path⟩, e, rfl, .whole at1.path cell, .whole at1.path at1.cell, at1.flat, .refl sc⟩
  | @elem x i g list acc =>
    cases n with
    | zero => exact Sim.fuel
    | succ n =>
      obtain ⟨b, _, look, -⟩ := sc.isList list
      rw [stripPlace, stripPlace]
      refine Sim.succ ?_
      simp only [placeResult, placePart]
      refine Sim.nested 1 1 ?_
      refine Sim.bindLeft (ownPlaceResult look n) fun a st ⟨e, e'⟩ => ?_
      rw [e', e]
      refine Sim.bindRight (detPlaceResult look) ?_
      refine (E n (Nat.lt_succ_self n) false false acc good sc).bind fun i j s' S' good ⟨e, f, m⟩ => ?_
      subst e
      refine Sim.bind (Q := fun k k' s'' S'' => k = k' ∧ s'' = s' ∧ S'' = S')
        (.still good (still_asInt i) fun _ _ _ => ⟨rfl, rfl, rfl⟩) fun j j' s'' S'' good ⟨e, e₁, e₂⟩ => ?_
      subst e e₁ e₂
      obtain ⟨b', v, at1, cell⟩ := m.scope.at1 k
      cases at1.look.symm.trans look
      refine (simIndexed good at1.path at1.kept cell at1.cell _).weaken fun a A s' S' _ ⟨⟨r, w, e, e', w', get, f⟩, e₁, e₂⟩ => ?_
      subst e₁ e₂
      exact ⟨b, r, w, look, at1.path, w', e, e', ⟨v, w'.1 ▸ cell, get⟩, ⟨v, w'.1 ▸ at1.cell, get⟩, f, m⟩
  | @field p f leaf =>
    have none : h.full (root p) = none := full_struct (at_root (p := .field p f) leaf)
    rw [none] at k; cases k

/-- Where a place that is read leads in both runs, and what is there. -/
abbrev Sight (x : Name) (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun a A s' S' =>
  ∃ b r w, env.lookup x = some b ∧ Leads s'.store S'.store b r ∧ a = .ref r ∧ A = .ref r ∧ Has s'.store r w ∧ Has S'.store r w ∧
    Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

omit [NoCopies q] in
/-- Where a place that is read leads. -/
theorem simSight {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {x : Name} {g : Held} (is : Names q h p x g) (k : Seen g x p)
    (good : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (placeResult q n env p) (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (Sight x h g env s S) := by
  rcases k with k | ⟨p, f, rfl⟩
  · refine (simPlace E is k good sc).weaken fun a A s' S' _ ⟨b, r, w, look, path, wi, e, e', has, has', f, m⟩ => ?_
    obtain ⟨b', look', -⟩ := m.scope.lookup k
    rw [look] at look'; cases look'
    exact ⟨b, r, w, look, .inl ⟨path, m.scope.owns k look, wi⟩, e, e', has, has', f, m⟩
  · cases is with
    | field leaf =>
      obtain ⟨b, r, look, l, own, det⟩ := lentPlace (t' := t) (T := T) (q := q) (prog := stripProgram q) sc leaf
      refine Sim.apart (own n) det fun a st ⟨e, e'⟩ => ?_
      rw [e']
      have ⟨v, w, c, c', _, part, fits⟩ := l
      exact ⟨good, b, r, w, look, .inr l, e, rfl, ⟨v, c, part⟩, ⟨v, c', part⟩, (by simpa [Fits] using fits : Kept w).1, .refl sc⟩

/-- What is at a place stays there in the explicit run while its variable has a value. -/
theorem Has.after {s' S : Array Value} {x : Name} {b : Binding} {r : Ref} {w : Value} (sc : Scope s' S h env) (k : h.full x = some true)
    (look : env.lookup x = some b) (is : Within r b) (has : Has S r w) : Has s' r w := by
  obtain ⟨b', v, at1, cell⟩ := sc.at1 k
  cases at1.look.symm.trans look
  exact has.cell (by rw [is.1, cell, at1.cell])

/-- What is at a place. -/
def readAt (prog : Program) (n : Nat) (env : Env) (p : Place) : EvalM Value := do (← placeResult prog n env p).read

omit [NoCopies q] in
theorem simRead {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {x : Name} {g : Held} (is : Names q h p x g) (k : Seen g x p)
    (good : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (readAt q n env p) (fun N => readAt (stripProgram q) N env (stripPlace p)) s S (ValQ h g env s S) := by
  refine (simSight E is k good sc).bind fun a A s' S' g ⟨b, r, w, _, _, e, e', has, has', f, m⟩ => ?_
  subst e e'
  exact Sim.apart (has.read f true).own (has'.read f true).det fun a st ⟨e, e'⟩ => by
    rw [e']; exact ⟨g, e, e ▸ f, m⟩

/-- What the explicit run gives of a place with ends around it, where the other run only locates the place.
A value that nothing uses (`d`) is gone. -/
abbrev SpotEnds (p : Place) (d : Bool) (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun a A s' S' =>
  ∃ x g b r w, Names q h p x g ∧ env.lookup x = some b ∧ Within r b ∧ a = .value (cond d .none w) ∧ A = .ref r ∧ Has S'.store r w ∧
    Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

/-- A place with ends around it, whose value the explicit run reads after the ends `pre`. -/
theorem simEnds {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {pre early post : List Place}
    (acc : expr q h (.withDrops (.place p) pre early post) = some h') (good : Good s S) (sc : Scope s.store S.store h env)
    (m : Nat) (ev : Evaluators) (d : Bool) :
    Sim t T (do
      let r ← placeResult q n env p
      dropAll q m env pre
      let v ← (do copied q m ev (← r.read) : EvalM Value)
      dropAll q m env early
      let v ← match (if d then some (destroy q m) else none : Option (Value → EvalM Unit)) with
        | some destroy => do destroy v; Pure.pure .none
        | none => Pure.pure v
      dropAll q m env post
      Pure.pure (Result.value v)) (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (SpotEnds (q := q) p d h h' env s S) := by
  obtain ⟨x, g, g', is, k, ds, k', ds', -⟩ := place_ends acc
  refine (simPlace E is k good sc).thenLeft fun a A s' S' good ⟨b, r, w, look, _, wi, e, e', has, has', f, mv⟩ => ?_
  subst e e'
  refine (ownDropAll mv.scope ds m).and fun _ st f₁ => ?_
  simp only [bind_assoc]
  refine ((Has.after f₁.scope k' look wi has').read (S := { s' with store := st }) f true).own.and fun v st' ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st' = st)
  refine (sureCopied (S := { s' with store := st }) _ _ _ _).own.and fun v' st' ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st' = st)
  rw [drops_append, Option.bind_eq_some_iff] at ds'
  obtain ⟨g₁, first, last⟩ := ds'
  refine (ownDropAll (s := { s' with store := st }) f₁.scope first m).and fun _ st₁ f₂ => ?_
  have rest : Own t (do dropAll q m env post; Pure.pure (Result.value (cond d .none v'))) { s' with store := st₁ } fun a s'' =>
      Good s'' S' ∧ SpotEnds (q := q) p d h h' env s S a (.ref r) s'' S' := by
    refine (ownDropAll (s := { s' with store := st₁ }) f₂.scope last m).and fun _ st₂ f₃ => ?_
    have f₄ := (f₁.trans f₂).trans f₃
    exact .pure ⟨f₄.good good rfl rfl, x, g, b, r, v', is, look, wi, rfl, rfl, has', f, mv.trans f₄.moves⟩
  cases d with
  | false => exact rest
  | true =>
    refine (f.ownDestroy q m).and fun _ st' e => ?_
    cases (congrArg St.store e : st' = st₁)
    exact rest

omit [NoCopies q] in
/-- The other run reads the place that it located. -/
theorem SpotEnds.read {x : EvalM Result} {p : Place}
    (sim : Sim t T x (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (SpotEnds (q := q) p false h h' env s S)) :
    Sim t T x (fun N => readAt (stripProgram q) N env (stripPlace p)) s S (ResQ h h' env s S) := by
  have := sim.bind (f := Pure.pure) (g := fun _ r => r.read) (Q' := ResQ h h' env s S)
    fun a A s' S' g ⟨_, _, _, r, w, _, _, _, e, e', has, f, m⟩ => by
      subst e e'
      exact Sim.apart (P := fun a s'' => a = .value w ∧ s'' = s') (.pure ⟨rfl, rfl⟩) (has.read f true).det fun a st ⟨e, e'⟩ => by
        rw [e']; exact ⟨g, e, f, m⟩
  simpa only [bind_pure, readAt] using this

/-- A level of the other run may be left out. -/
theorem Sim.unnest {x : EvalM α} {y : Nat → EvalM β} {Q : Post α β} (sim : Sim t T x (fun N => Interp.nested 1 (y N)) s S Q) : Sim t T x y s S Q := by
  have run (N D : Nat) := run_nested (T := T) (S := S) (y := y N) (k := 1) (D := D + 1) (by omega)
  simp only [Nat.add_sub_cancel] at run
  intro d
  obtain ⟨K, sim⟩ := sim d
  refine ⟨K, ?_⟩
  generalize x.solo (s.at t d) = p at sim ⊢
  cases sim with
  | fuel => exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N (D + 1) hN (by omega)
    rw [run] at e
    generalize (y N).solo (S.at T D) = p at e ⊢
    obtain ⟨r | r, M'⟩ := p <;> cases e
    exact ⟨w, _, rfl⟩
  | @ok a b s S' g q h =>
    refine .ok g q fun N D hN hD => ?_
    have e := h N (D + 1) hN (by omega)
    rw [run] at e
    generalize (y N).solo (S.at T D) = p at e ⊢
    obtain ⟨r | r, M'⟩ := p
    · cases e
    · have e₂ : { M' with depth := M'.depth + 1 } = S'.at T (D + 1) := congrArg Prod.snd e
      cases congrArg Prod.fst e
      cases M'
      simp only [St.at, Machine.mk.injEq, Nat.add_right_cancel_iff] at e₂
      simp [St.at, e₂]
  | returned _ q => cases q
  | hard k h =>
    refine .hard k fun N D hN hD => ?_
    obtain ⟨M, e, same⟩ := h N (D + 1) hN (by omega)
    rw [run] at e
    generalize (y N).solo (S.at T D) = p at e ⊢
    obtain ⟨r | r, M'⟩ := p <;> cases e
    exact ⟨_, rfl, same⟩

/-- A copy that the other run gives memory of its own is the value itself. -/
theorem Sim.owning {x : EvalM α} {y : Nat → EvalM Value} {Q : Post α Value} (sim : Sim t T x y s S Q) :
    Sim t T x (fun N => y N >>= ownMemory) s S Q := by
  have := sim.bind (f := Pure.pure) (g := fun _ => ownMemory) (Q' := Q) fun a b s' S' g q =>
    Sim.apart (P := fun a' s'' => a' = a ∧ s'' = s') (.pure ⟨rfl, rfl⟩) (sureOwn b).det fun a st ⟨e, e'⟩ => by
      rw [e, e']; exact ⟨g, q⟩
  simpa only [bind_pure] using this

theorem Sim.owningLeft {x : EvalM Value} {y : Nat → EvalM β} {Q : Post Value β} (sim : Sim t T x y s S Q) :
    Sim t T (x >>= ownMemory) y s S Q :=
  sim.thenLeft fun a _ _ _ g q => (sureOwn a).own.weaken fun _ _ ⟨e, e'⟩ => by rw [e, e']; exact ⟨g, q⟩

theorem run_owning {y : EvalM Value} {m : Machine} : ((y >>= ownMemory).solo m).2 = (y.solo m).2 ∧
    match (y.solo m).1 with
      | .error e => ((y >>= ownMemory).solo m).1 = .error e
      | .ok v => ((y >>= ownMemory).solo m).1 = .ok (if (y.solo m).2.book.entries.isEmpty then v else v.apart partDepth) := by
  rw [runReadBind]
  generalize y.solo m = p
  obtain ⟨r | v, M⟩ := p <;> exact ⟨rfl, rfl⟩

theorem Sim.owned {x : EvalM α} {y : Nat → EvalM Value} {Q : Post α Value} (sim : Sim t T x (fun N => y N >>= ownMemory) s S Q) :
    Sim t T x y s S Q := by
  have back {N D : Nat} {p : Except Signal Value × Machine} (e : (y N >>= ownMemory).solo (S.at T D) = p)
      (quiet : ∀ v, p.1 = .ok v → p.2.book.entries = #[]) : (y N).solo (S.at T D) = p := by
    obtain ⟨state, is⟩ := run_owning (y := y N) (m := S.at T D)
    rw [e] at state is
    generalize (y N).solo (S.at T D) = p' at state is
    obtain ⟨r, M⟩ := p
    obtain ⟨r' | v, M'⟩ := p' <;> cases state
    · cases is; rfl
    · cases is
      have := quiet _ rfl
      simp only at this
      simp [this]
  intro d
  obtain ⟨K, sim⟩ := sim d
  refine ⟨K, ?_⟩
  generalize x.solo (s.at t d) = p at sim ⊢
  cases sim with
  | fuel => exact .fuel
  | stuck h => exact .stuck fun N D hN hD => (h N D hN hD).imp fun _ h => h.imp fun _ e => back e nofun
  | @ok a b s S' g q h => exact .ok g q fun N D hN hD => back (h N D hN hD) fun _ _ => S'.quiet.entries
  | returned _ q => cases q
  | hard k h => exact .hard k fun N D hN hD => (h N D hN hD).imp fun _ ⟨e, same⟩ => ⟨back e (by intro _ e; cases e), same⟩

/-- A program with no copy initializer reads a place as it is. -/
theorem evalExpr_place {prog : Program} [NoCopies prog] (n : Nat) (env : Env) (p : Place) (st : Bool) :
    evalExpr prog (n + 1) env (.place p) st = nested 1 (readAt prog n env p >>= ownMemory) := by
  simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, readAt, copied_own, bind_assoc]

theorem Sim.placeLeft {prog : Program} [NoCopies prog] {p : Place} {x : EvalM α} {Q : Post α Value} {st : Bool}
    (sim : Sim t T x (fun N => evalExpr prog N env (.place p) st) s S Q) : Sim t T x (fun N => readAt prog N env p) s S Q := by
  have := sim.up
  simp only [evalExpr_place] at this
  exact this.unnest.owned

theorem Sim.placeRight {prog : Program} [NoCopies prog] {p : Place} {x : EvalM α} {Q : Post α Value} (st : Bool)
    (sim : Sim t T x (fun N => readAt prog N env p) s S Q) : Sim t T x (fun N => evalExpr prog N env (.place p) st) s S Q := by
  refine Sim.succ ?_
  simp only [evalExpr_place]
  exact sim.owning.rightNested 1

end MojoGrimoire.Soundness.Ended
