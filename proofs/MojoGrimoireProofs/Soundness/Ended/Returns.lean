import MojoGrimoireProofs.Soundness.Ended.Assignments

/-!
`print`, a call for its effect and `return` in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {c : Nat} {κ : Ctx}

/-- The statement `print(…)`. -/
theorem printStep {n N : Nat} (O : OperandOk q n) (hN : 8 * n + 7 ≤ N) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.print args)) (execStmt (stripProgram q) (N + 1) false env (.print (stripExprs args))) s S
      (Left κ (some h'') env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, Stmt.unmade?, printStmt, printLine_unmarked (written_unmarked k).1,
    printLine_unmarked (written_unmarked k).2, bind_assoc, pure_bind]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind ((writtenStep O (by omega) k k' g sc _ _).more (by omega)) fun r r' s' S' g' ⟨e, fl, fl', m⟩ => ?_
  obtain ⟨w, ts⟩ := r
  obtain ⟨w', ts'⟩ := r'
  cases e
  simp only [destroyWritten_flat fl, destroyWritten_flat fl', pure_bind]
  refine Sim.bind (Q := fun _ _ s'' S'' => s''.store = s'.store ∧ S''.store = S'.store) (Sim.emit g' ⟨rfl,
    rfl⟩) fun _ _ s'' S'' g ⟨e, e'⟩ => ?_
  rw [← e, ← e'] at m
  exact .pure g (m.ended sc i f)

/-- A call for its effect. -/
theorem effectStep {n N : Nat} (R : ResultOk q n) (hN : 8 * n + 7 ≤ N) {e : Expr} (is : isCall (stripExpr e) = true)
    (k : expr q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.expr e)) (execStmt (stripProgram q) (N + 1) false env (.expr (stripExpr e))) s S
      (Left κ (some h') env s.store.size) (Back κ s.store.size) := by
  have eq : ∀ {prog : Program} {n : Nat} {e : Expr}, (∀ p, e ≠ .place p) → (∀ p, e ≠ .transfer p) →
      execStmt prog (n + 1) false env (.expr e) = nested 1 (do destroy prog n (← evalResult prog n env e true).owned; Pure.pure env) := by
    intro prog n e a b
    simp only [execStmt, Stmt.unmade?]
  rw [eq (by rintro p rfl; simp [stripExpr, isCall] at is) (by rintro p rfl; simp [stripExpr, isCall] at is),
    eq (by rintro p e; simp [e, isCall] at is) (by rintro p e; simp [e, isCall] at is)]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind ((R (by omega) true false false k g sc).more (by omega)) fun r r' s' S' g' ⟨w, e, e', fl, m⟩ => ?_
  subst e e'
  refine Sim.bindLeft (fl.ownDestroy q n) fun _ st e => ?_
  cases (congrArg St.store e : st = _)
  exact Sim.bindRight (fl.detDestroy _ (by omega)) (by omega) (.pure g' (m.ended sc i f))

/-- `return` with no value. -/
theorem retNone {n N : Nat} (k : Ended.ends κ.muts h = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.ret none)) (execStmt (stripProgram q) (N + 1) false env (.ret none)) s S
      (Left κ none env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, Stmt.unmade?, returnStmt, pure_bind]
  exact Sim.level (.throwReturned g ⟨Nat.le_refl _, .none, rfl, rfl, trivial, Ctx.ends i sc k, f⟩)

/-- What `return` gives of a variable. -/
def fromVar (prog : Program) (n : Nat) (env : Env) (b : Binding) : EvalM Result := do
  Pure.pure (.value (← if b.owned then do moved prog n (evaluators prog n env) (← take b.ref)
    else do copied prog n (evaluators prog n env) (← readRef b.ref)))

theorem evalReturn_var {n : Nat} {x : Name} {b : Binding} (look : env.lookup x = some b) :
    evalReturn prog (n + 1) env (.place (.var x)) = nested 1 (fromVar prog n env b) := by
  simp only [evalReturn, returnedValue, look, fromVar]

theorem detFromVar {x : Name} {b : Binding} (at1 : At1 S.store env x b v) (n : Nat) :
    ∃ st, Det T 0 (fromVar prog n env b) S (.value v) { S with store := st } ∧ Purged (Owned env) S.store st := by
  unfold fromVar
  cases o : b.owned with
  | true =>
    have c := cleared_set (s := S.store) (l := b.ref.loc)
    have own : Owned env b.ref.loc := ⟨_, mem_of_lookup at1.look, o, rfl⟩
    refine ⟨S.store.set! b.ref.loc .uninit, ?_, c.size, fun l => ?_, fun l no => c.rest l fun e => no (e ▸ own)⟩
    · simp only [ite_true]
      refine (detTake at1.path at1.cell at1.flat).bind ?_
      rw [at1.flat.moved]
      exact .pure
    · by_cases is : l = b.ref.loc
      · subst is; exact .inr (c.gone _ at1.cell)
      · exact .inl (c.rest l is)
  | false =>
    refine ⟨S.store, ?_, .refl⟩
    simp only [Bool.false_eq_true, ite_false]
    refine (detRead at1.path at1.cell at1.flat true).bind ?_
    rw [at1.flat.copied]
    exact .pure

theorem evalReturn_other {n : Nat} {e : Expr} (no : ∀ x, e ≠ .place (.var x)) :
    evalReturn prog (n + 1) env e = nested 1 (do Pure.pure (.value (← movedFrom prog n (evaluators prog n env) e
      (← evalExpr prog n env e true)))) := by
  unfold evalReturn returnedValue
  split
  · exact absurd rfl (no _)
  · rfl

theorem returnStep {n N : Nat} (E : ExprOk q n) (hN : 8 * n + 7 ≤ N) {e : Expr} (k : expr q h e = some h') (k' :
    Ended.ends κ.muts h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (evalReturn q (n + 1) env e) (evalReturn (stripProgram q) (N + 1) env (stripExpr e)) s S (Back κ s.store.size) := by
  have back : ∀ {w : Value} {s' S' : St}, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store →
      Back κ s.store.size (.value w) (.value w) s' S' := fun g fl m =>
    ⟨m.size, _, rfl, rfl, fl, Ctx.ends i m.scope k', m.frame sc i f⟩
  have sim := (E (N := N) (by omega) (t := t) (T := T) true true k g sc).more (c' := 7) (by omega)
  by_cases isL : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := isL
    obtain ⟨rfl, held'⟩ := read_some (by simpa only [expr] using k)
    obtain ⟨b, v, at1, cell⟩ := sc.at1 held'
    rw [stripExpr, stripPlace, evalReturn_var at1.look, evalReturn_var at1.look]
    obtain ⟨st, d, p⟩ := detFromVar (T := t) (prog := q) (S := s) ⟨at1.look, at1.path, at1.flat, cell⟩ n
    obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1 N
    refine Sim.level (Sim.apart d.own D (by omega) fun a st' ⟨e, e'⟩ => ?_)
    subst e
    cases (congrArg St.store e' : st' = _)
    exact ⟨⟨g.output, g.system, p.size.trans (g.size.trans P.size.symm), p.plain g.left, P.plain g.right⟩,
      Purged.back i.owned (back g at1.flat (.refl sc)) p P⟩
  · rw [evalReturn_other fun x e => isL ⟨x, e⟩]
    by_cases isR : ∃ x, stripExpr e = .place (.var x)
    · obtain ⟨x, is⟩ := isR
      obtain ⟨b, v, at1, -⟩ := sc.at1 (place_read k is)
      rw [is] at sim ⊢
      rw [evalReturn_var at1.look]
      obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1 N
      have both : Sim t T 7 (do Pure.pure (.value (← movedFrom q n (evaluators q n env) e (← evalExpr q n env e true))))
          (do let _ ← evalExpr (stripProgram q) N env (.place (.var x)) true; fromVar (stripProgram q) N env b) s S
          (Back κ s.store.size) := by
        have sim' := (sim.swap (k := 2) (k' := 2) (Q' := fun a _ s' S' => S' = S ∧ ValQ h h' env s S a v s' S')
            (detVar at1 (prog := stripProgram q) (n := N) (by omega) true)
          (detVar at1 (prog := stripProgram q) (n := N) (by omega) true) fun a s' m => ⟨rfl, m⟩).more (c' := 7) (by omega)
        refine sim'.bind fun a _ s' S' g' ⟨e, e', fl, m⟩ => ?_
        subst e e'
        rw [fl.movedFrom]
        simp only [pure_bind]
        refine Sim.bindRight (x := Pure.pure _) (y := fromVar _ N env b) (g := Pure.pure) D (by omega) ?_ |> fun h => by simpa using h
        have := Purged.back i.owned (back g' fl m) (.refl (s := s'.store)) P
        exact .pure ⟨g'.output, g'.system, g'.size.trans P.size.symm, g'.left, P.plain g'.right⟩ this
      refine Sim.level fun d D' hd => ?_
      have := both d D' hd
      rw [runReadBind (evalExpr (stripProgram q) N env _ true), detVar at1 (by omega) true D' (by omega)] at this
      exact this
    · rw [evalReturn_other fun x e => isR ⟨x, e⟩]
      refine Sim.level (sim.bind fun v w s' S' g' ⟨e, fl, m⟩ => ?_)
      subst e
      rw [fl.movedFrom, fl.movedFrom]
      simp only [pure_bind]
      exact .pure g' (back g' fl m)

/-- `return` with a value. -/
theorem retSome {n N : Nat} (E : ∀ m ≤ n, ExprOk q m) (hN : 8 * n + 7 ≤ N) {e : Expr} (no : (Stmt.ret (some e)).unmade? = none)
    (no' : (Stmt.ret (some (stripExpr e))).unmade? = none) (k : expr q h e = some h') (k' : Ended.ends κ.muts h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.ret (some e))) (execStmt (stripProgram q) (N + 1) false env (.ret (some (stripExpr e)))) s S
      (Left κ none env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, no, no', returnStmt, Bool.false_eq_true, ite_false]
  refine Sim.level ?_
  cases n with
  | zero => exact fun _ _ _ => .fuel
  | succ n =>
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    refine Sim.bind (Sim.noReturn ((returnStep (E n (by omega)) (by omega) k k' g sc i f).more (by omega))) fun r r' s' S' g' b => ?_
    exact .throwReturned g' b

end MojoGrimoire.Soundness.Ended
