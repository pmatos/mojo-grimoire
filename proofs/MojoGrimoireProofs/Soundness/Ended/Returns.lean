import MojoGrimoireProofs.Soundness.Ended.Assignments

/-!
`print`, a call for its effect and `return` in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- The statement `print(…)`. -/
theorem printStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.print args)) (fun N => execStmt (stripProgram q) (N + 1) false env (.print (stripExprs args))) s S
      (Left κ (some h'') env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, Stmt.unmade?, printStmt, printLine_unmarked (written_unmarked k).1,
    printLine_unmarked (written_unmarked k).2, bind_assoc, pure_bind]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (writtenStep O k k' g sc _ _) fun r r' s' S' g' ⟨e, fl, fl', m⟩ => ?_
  obtain ⟨w, ts⟩ := r
  obtain ⟨w', ts'⟩ := r'
  cases e
  simp only [destroyWritten_flat fl, destroyWritten_flat fl', pure_bind]
  refine Sim.bind (Q := fun _ _ s'' S'' => s''.store = s'.store ∧ S''.store = S'.store) (Sim.emit g' ⟨rfl,
    rfl⟩) fun _ _ s'' S'' g ⟨e, e'⟩ => ?_
  rw [← e, ← e'] at m
  exact .pure g (m.ended sc i f)

omit [NoCopies q] in
/-- A call for its effect. -/
theorem effectStep {n : Nat} (R : ResultOk q n) {e : Expr} (is : isCall (stripExpr e) = true)
    (k : expr q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.expr e)) (fun N => execStmt (stripProgram q) (N + 1) false env (.expr (stripExpr e))) s S
      (Left κ (some h') env s.store.size) (Back κ s.store.size) := by
  have eq : ∀ {prog : Program} {n : Nat} {e : Expr}, (∀ p, e ≠ .place p) → (∀ p, e ≠ .transfer p) →
      execStmt prog (n + 1) false env (.expr e) = nested 1 (do destroy prog n (← evalResult prog n env e true).owned; Pure.pure env) := by
    intro prog n e a b
    simp only [execStmt, Stmt.unmade?]
  rw [eq (by rintro p rfl; simp [stripExpr, isCall] at is) (by rintro p rfl; simp [stripExpr, isCall] at is)]
  simp only [eq (prog := stripProgram q) (e := stripExpr e) (by rintro p e; simp [e, isCall] at is)
    (by rintro p e; simp [e, isCall] at is)]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (R true false false k g sc) fun r r' s' S' g' ⟨w, e, e', fl, m⟩ => ?_
  subst e e'
  refine Sim.bindLeft (fl.ownDestroy q n) fun _ st e => ?_
  cases (congrArg St.store e : st = _)
  exact Sim.bindRight (fl.detDestroy _) (.pure g' (m.ended sc i f))

omit [NoCopies q] in
/-- `return` with no value. -/
theorem retNone {n : Nat} (k : Ended.ends κ.muts h = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.ret none)) (fun N => execStmt (stripProgram q) (N + 1) false env (.ret none)) s S
      (Left κ none env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, Stmt.unmade?, returnStmt, pure_bind]
  exact Sim.level (.throwReturned g ⟨Nat.le_refl _, .none, rfl, rfl, flat_none, Ctx.ends i sc k, f⟩)

/-- What `return` gives of a variable. -/
def fromVar (prog : Program) (n : Nat) (env : Env) (b : Binding) : EvalM Result := do
  Pure.pure (.value (← if b.owned then do moved prog n (evaluators prog n env) (← take b.ref)
    else do copied prog n (evaluators prog n env) (← readRef b.ref)))

omit [NoCopies prog] in
theorem evalReturn_var {n : Nat} {x : Name} {b : Binding} (look : env.lookup x = some b) :
    evalReturn prog (n + 1) env (.place (.var x)) = nested 1 (fromVar prog n env b) := by
  simp only [evalReturn, returnedValue, look, fromVar]

theorem ownFromVar {x : Name} {b : Binding} (at1 : At1 s.store env x b v) (n : Nat) :
    Own t (fromVar prog n env b) s fun r s' => r = .value v ∧ Purged (Owned env) s.store s'.store := by
  unfold fromVar
  cases o : b.owned with
  | true =>
    have c := cleared_set (s := s.store) (l := b.ref.loc)
    have own : Owned env b.ref.loc := ⟨_, mem_of_lookup at1.look, o, rfl⟩
    simp only [ite_true]
    refine (detTake at1.path at1.cell at1.flat).own.and fun a st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    rw [at1.flat.moved]
    refine .pure ⟨rfl, c.size, fun l => ?_, fun l no => c.rest l fun e => no (e ▸ own)⟩
    by_cases is : l = b.ref.loc
    · subst is; exact .inr (c.gone _ at1.cell)
    · exact .inl (c.rest l is)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine (detRead at1.path at1.cell at1.flat true).own.and fun a st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    rw [at1.flat.copied]
    exact .pure ⟨rfl, .refl⟩

theorem detFromVar {x : Name} {b : Binding} (at1 : At1 S.store env x b v) :
    ∃ st, Det T (fun n => fromVar prog n env b) S (.value v) { S with store := st } ∧ Purged (Owned env) S.store st := by
  unfold fromVar
  cases o : b.owned with
  | true =>
    have c := cleared_set (s := S.store) (l := b.ref.loc)
    have own : Owned env b.ref.loc := ⟨_, mem_of_lookup at1.look, o, rfl⟩
    refine ⟨S.store.set! b.ref.loc .uninit, ?_, c.size, fun l => ?_, fun l no => c.rest l fun e => no (e ▸ own)⟩
    · simp only [ite_true]
      refine (detTake at1.path at1.cell at1.flat).det.bind ?_
      simp only [at1.flat.moved]
      exact .pure
    · by_cases is : l = b.ref.loc
      · subst is; exact .inr (c.gone _ at1.cell)
      · exact .inl (c.rest l is)
  | false =>
    refine ⟨S.store, ?_, .refl⟩
    simp only [Bool.false_eq_true, ite_false]
    refine (detRead at1.path at1.cell at1.flat true).det.bind ?_
    simp only [at1.flat.copied]
    exact .pure

/-- A computation of the other run that gives a value and changes nothing may be left out. -/
theorem Sim.skipRight {α β δ : Type} {x : EvalM α} {y : Nat → EvalM β} {g : Nat → β → EvalM δ} {b : β} {Q : Post α δ}
    {R : RetPost} (h : Det T y S b S) (sim : Sim t T x (fun N => y N >>= g N) s S Q R) : Sim t T x (fun N => g N b) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h
  obtain ⟨K', sim⟩ := sim d
  refine ⟨max K K', sim.via fun N D hN hD => ⟨N, by omega, by omega, ?_⟩⟩
  rw [runReadBind, h N D (by omega) (by omega)]

omit [NoCopies prog] in
theorem evalReturn_other {n : Nat} {e : Expr} (no : ∀ x, e ≠ .place (.var x)) :
    evalReturn prog (n + 1) env e = nested 1 (do Pure.pure (.value (← movedFrom prog n (evaluators prog n env) e
      (← evalExpr prog n env e true)))) := by
  unfold evalReturn returnedValue
  split
  · exact absurd rfl (no _)
  · rfl

theorem returnStep {n : Nat} (E : ExprOk q n) {e : Expr} (k : expr q h e = some h') (k' :
    Ended.ends κ.muts h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (evalReturn q (n + 1) env e) (fun N => evalReturn (stripProgram q) (N + 1) env (stripExpr e)) s S (Back κ s.store.size) := by
  have back : ∀ {w : Value} {s' S' : St}, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store →
      Back κ s.store.size (.value w) (.value w) s' S' := fun g fl m =>
    ⟨m.size, _, rfl, rfl, fl, Ctx.ends i m.scope k', m.frame sc i f⟩
  have sim := (E (t := t) (T := T) true true k g sc)
  by_cases isL : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := isL
    obtain ⟨rfl, held'⟩ := read_some (by simpa only [expr] using k)
    obtain ⟨b, v, at1, cell⟩ := sc.at1 held'
    rw [stripExpr, stripPlace, evalReturn_var at1.look]
    simp only [evalReturn_var at1.look]
    obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1
    refine Sim.level (Sim.apart (ownFromVar (prog := q) (s := s) ⟨at1.look, at1.path, at1.flat, cell⟩ n) D fun a st ⟨e, p⟩ => ?_)
    subst e
    exact ⟨⟨g.output, g.system, p.size.trans (g.size.trans P.size.symm), p.plain g.left, P.plain g.right⟩,
      Purged.back i.owned (back g at1.flat (.refl sc)) p P⟩
  · rw [evalReturn_other fun x e => isL ⟨x, e⟩]
    by_cases isR : ∃ x, stripExpr e = .place (.var x)
    · obtain ⟨x, is⟩ := isR
      obtain ⟨b, v, at1, -⟩ := sc.at1 (place_read k is)
      rw [is] at sim ⊢
      simp only [evalReturn_var at1.look]
      obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1
      have same := detVar (T := T) at1 (prog := stripProgram q) true
      have sim' := sim.swap (Q' := fun a w s' S' => S' = S ∧ w = v ∧ ValQ h h' env s S a w s' S') same same
        fun a s' m => ⟨rfl, rfl, m⟩
      refine Sim.level (Sim.skipRight (g := fun N _ => fromVar (stripProgram q) N env b) same (sim'.bind
        fun a w s' S' g' ⟨e, e₁, e', fl, m⟩ => ?_))
      subst e e₁ e'
      rw [fl.movedFrom]
      simp only [pure_bind]
      refine Sim.apart (P := fun a st => a = .value _ ∧ st = s') (.pure ⟨rfl, rfl⟩) D fun a st ⟨e, e'⟩ => ?_
      subst e
      cases (congrArg St.store e' : st = _)
      exact ⟨⟨g'.output, g'.system, g'.size.trans P.size.symm, g'.left, P.plain g'.right⟩,
        Purged.back i.owned (back g' fl m) .refl P⟩
    · simp only [evalReturn_other fun x e => isR ⟨x, e⟩]
      refine Sim.level (sim.bind fun v w s' S' g' ⟨e, fl, m⟩ => ?_)
      subst e
      simp only [fl.movedFrom, pure_bind]
      exact .pure g' (back g' fl m)

/-- `return` with a value. -/
theorem retSome {n : Nat} (E : ∀ m ≤ n, ExprOk q m) {e : Expr} (no : (Stmt.ret (some e)).unmade? = none)
    (no' : (Stmt.ret (some (stripExpr e))).unmade? = none) (k : expr q h e = some h') (k' : Ended.ends κ.muts h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.ret (some e))) (fun N => execStmt (stripProgram q) (N + 1) false env (.ret (some (stripExpr e)))) s S
      (Left κ none env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, no, no', returnStmt, Bool.false_eq_true, ite_false]
  refine Sim.level ?_
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    refine Sim.succ ?_
    refine Sim.bind (Sim.noReturn (returnStep (E n (by omega)) k k' g sc i f)) fun r r' s' S' g' b => ?_
    exact .throwReturned g' b

end MojoGrimoire.Soundness.Ended
