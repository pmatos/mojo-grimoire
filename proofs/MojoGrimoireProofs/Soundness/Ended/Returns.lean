import MojoGrimoireProofs.Soundness.Ended.ElementStep

/-!
`print`, an expression that stands alone and `return` in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- The statement `print(…)`. -/
theorem printStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.print args)) (fun N => execStmt (stripProgram q) (N + 1) false env (.print (stripExprs args))) s S
      (Left κ (some h'') env s.store S.store) (Back κ s.store S.store) := by
  simp only [execStmt, Stmt.unmade?, printStmt, printLine_unmarked (written_unmarked k).1,
    printLine_unmarked (written_unmarked k).2, bind_assoc, pure_bind]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (Sim.turn g) fun _ _ _ _ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine Sim.bind (writtenStep O k k' g sc _ _) fun r r' s' S' g' ⟨e, fl, fl', m⟩ => ?_
  obtain ⟨w, ts⟩ := r
  obtain ⟨w', ts'⟩ := r'
  cases e
  simp only [destroyWritten_flat fl, destroyWritten_flat fl', pure_bind]
  refine Sim.bind (Q := fun _ _ s'' S'' => s''.store = s'.store ∧ S''.store = S'.store) (Sim.writeText g' fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ s'' S'' g ⟨e, e'⟩ => ?_
  rw [← e, ← e'] at m
  exact .pure g (m.ended sc i f)

theorem expr_effect {prog : Program} {n : Nat} {e : Expr} (a : ∀ p, e ≠ .place p) (b : ∀ p, e ≠ .transfer p) :
    execStmt prog (n + 1) false env (.expr e) = nested 1 (do destroy prog n (← evalResult prog n env e true).owned; Pure.pure env) := by
  simp only [execStmt, Stmt.unmade?]

/-- A place with ends around it, whose value nothing takes: the other run only locates the place. -/
theorem effectEnds {n : Nat} (E : ∀ m ≤ n, ExprOk q m) {e : Expr} {p : Place} (is : stripExpr e = .place p)
    (no : ∀ p, e ≠ .place p) (k : expr q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalResult q n env e true) (fun N => placeResult (stripProgram q) N env p) s S
      (fun a _ s' S' => ∃ w, a = .value w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store) := by
  cases shape k with
  | bare b =>
    cases b with
    | place => exact absurd rfl (no _)
    | _ => rw [stripExpr] at is; cases is
  | @ends a pre early post b =>
    rw [ends_strip] at is
    cases b with
    | place =>
      rw [stripExpr] at is
      cases is
      refine (endsResult (fun m hm => E m (Nat.le_of_lt hm)) true false k g sc).weaken ?_
      exact fun a A s' S' _ ⟨_, _, _, _, w, _, _, _, e, _, _, fl, m⟩ => ⟨_, e, by simp [Flat], m⟩
    | _ => rw [stripExpr] at is; cases is
  | @twice p' a b c pre early post kn =>
    rw [ends_strip, ends_strip, stripExpr] at is
    cases is
    obtain ⟨g', full, acc, ds⟩ := place_twice kn k
    obtain ⟨_, _, _, -, -, -, -, -, same⟩ := place_ends acc
    have outer : explicitBuiltinCopy q env (.withDrops (.withDrops (.place p') a b c) pre early post) =
      .withDrops (.withDrops (.place p') a b c) pre early post := twice_explicit acc q env
    cases n with
    | zero => exact Sim.fuel
    | succ n =>
      have inner : Sim t T (evalExpr q n env (.withDrops (.place p') a b c))
          (fun N => placeResult (stripProgram q) N env (stripPlace p')) s S
          (fun w _ s' S' => Flat w ∧ Moves h g' env s.store S.store s'.store S'.store) := by
        cases n with
        | zero => exact Sim.fuel
        | succ n =>
          rw [evalExpr_ends acc]
          refine Sim.leftNested 1 ?_
          refine (endsResult (fun m hm => E m (by omega)) false false acc g sc).thenLeft
            fun a A s' S' g' ⟨_, _, _, _, w, _, _, _, e, _, _, fl, m⟩ => ?_
          subst e
          exact .pure ⟨g', fl, m⟩
      rcases full with e | e | e | rfl | e
      all_goals try obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil e
      all_goals
        simp only [evalResult, outer, same]
        refine Sim.leftNested 1 ?_
        simp only [evalReleased]
        refine inner.thenLeft fun w _ s' S' g₂ ⟨fl, m⟩ => ?_
        exact (ownDropAll m.scope ds n).and fun _ st fewer => .pure ⟨fewer.good g₂ rfl rfl, w, rfl, fl, m.trans fewer.moves⟩

omit [NoCopies q] in
/-- A variable that is not even read. -/
theorem effectVar {n : Nat} {x : Name} (known : (h.full x).isSome = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.expr (.place (.var x)))) (fun N => execStmt (stripProgram q) (N + 1) false env
      (.expr (stripExpr (.place (.var x))))) s S (Left κ (some h) env s.store S.store) (Back κ s.store S.store) := by
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, -⟩ := sc.lookup known
  simp only [stripExpr, stripPlace, execStmt, Stmt.unmade?]
  refine Sim.level (Sim.noReturn (Sim.apart (P := fun a st => a = env ∧ st.store = s.store ∧ Good st S) ?_
    ((detPlaceResult look).bind .pure) fun a st ⟨e, e', g⟩ => ⟨g, ?_⟩))
  · exact (ownPlaceResult look n).and fun _ st ⟨_, e⟩ => by
      cases (congrArg St.store e : st = _)
      exact .pure ⟨rfl, rfl, g⟩
  · subst e
    cases (e' : st = _)
    exact (Moves.refl sc).ended sc i f

/-- An expression for its effect. -/
theorem effectStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (R : ResultOk q n) {e : Expr} (k : expr q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.expr e)) (fun N => execStmt (stripProgram q) (N + 1) false env (.expr (stripExpr e))) s S
      (Left κ (some h') env s.store S.store) (Back κ s.store S.store) := by
  by_cases bare : ∃ p, e = .place p
  · obtain ⟨p, rfl⟩ := bare
    obtain ⟨x, is, full⟩ := place_acc k
    simp only [stripExpr, execStmt, Stmt.unmade?]
    refine Sim.level (Sim.noReturn ?_)
    exact (simSight (fun m hm => E m (Nat.le_of_lt hm)) is full g sc).bind
      fun a A s' S' g' ⟨_, _, _, _, _, _, _, _, _, _, m⟩ => .pure g' (m.ended sc i f)
  have noT : ∀ p, e ≠ .transfer p := by rintro p rfl; cases shape k with | bare b => cases b
  rw [expr_effect (fun p is => bare ⟨p, is⟩) noT]
  by_cases place : ∃ p, stripExpr e = .place p
  · obtain ⟨p, is⟩ := place
    simp only [is, execStmt, Stmt.unmade?]
    refine Sim.level (Sim.noReturn ?_)
    refine Sim.bind (effectEnds E is (fun p is => bare ⟨p, is⟩) k g sc) fun r r' s' S' g' ⟨w, e, fl, m⟩ => ?_
    subst e
    refine Sim.bindLeft (fl.ownDestroy q n) fun _ st e => ?_
    cases (congrArg St.store e : st = _)
    exact .pure g' (m.ended sc i f)
  simp only [expr_effect (fun p is => place ⟨p, is⟩) (show ∀ p, stripExpr e ≠ .transfer p by
    intro p is; have := strip_bare k; rw [is] at this; cases this)]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (R true true false false (fun _ p is => place ⟨p, is⟩) k g sc) fun r r' s' S' g' ⟨v, v', w, e, e', fl, fl', _, m⟩ => ?_
  subst e e'
  refine Sim.bindLeft (fl.1.ownDestroy q n) fun _ st e => ?_
  cases (congrArg St.store e : st = _)
  exact Sim.bindRight (fl'.1.detDestroy _) (.pure g' (m.ended sc i f))

omit [NoCopies q] in
/-- `return` with no value. -/
theorem retNone {n : Nat} (k : Ended.ends κ.exit h = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.ret none)) (fun N => execStmt (stripProgram q) (N + 1) false env (.ret none)) s S
      (Left κ none env s.store S.store) (Back κ s.store S.store) := by
  simp only [execStmt, Stmt.unmade?, returnStmt, pure_bind]
  exact Sim.level (.throwReturned g ⟨.refl, .none, rfl, rfl, flat_none, Ctx.ends i sc k, f⟩)

/-- What `return` gives of a variable. -/
def fromVar (prog : Program) (n : Nat) (env : Env) (b : Binding) : EvalM Result := do
  Pure.pure (.value (← if b.owned then do moved prog n (evaluators prog n env) (some b.ty) (← take b.ref)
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
    rw [moved_still]
    exact .pure ⟨rfl, c.purged at1.cell at1.flat.plain.other own⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine (detRead at1.path at1.cell at1.flat true).own.and fun a st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    refine (sureCopied _ _ _ _).own.and fun a st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    exact .pure ⟨rfl, .refl⟩

theorem detFromVar {x : Name} {b : Binding} (at1 : At1 S.store env x b v) :
    ∃ st, Det T (fun n => fromVar prog n env b) S (.value v) { S with store := st } ∧ Purged (Owned env) S.store st := by
  unfold fromVar
  cases o : b.owned with
  | true =>
    have c := cleared_set (s := S.store) (l := b.ref.loc)
    have own : Owned env b.ref.loc := ⟨_, mem_of_lookup at1.look, o, rfl⟩
    refine ⟨S.store.set! b.ref.loc .uninit, ?_, c.purged at1.cell at1.flat.plain.other own⟩
    simp only [ite_true]
    refine (detTake at1.path at1.cell at1.flat).det.bind ?_
    simp only [moved_still]
    exact .pure
  | false =>
    refine ⟨S.store, ?_, .refl⟩
    simp only [Bool.false_eq_true, ite_false]
    refine (detRead at1.path at1.cell at1.flat true).det.bind ?_
    exact (detCopied _ _).bind .pure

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
    evalReturn prog (n + 1) env e = nested 1 (do Pure.pure (.value (← movedFrom prog n (evaluators prog n env) env e
      (← evalExpr prog n env e true)))) := by
  unfold evalReturn returnedValue
  split
  · exact absurd rfl (no _)
  · rfl

/-- What the other run gives is what it gives by itself. -/
theorem Sim.known {α β : Type} {x : EvalM α} {y : Nat → EvalM β} {b : β} {S₁ : St} {Q : Post α β} (d : Det T y S b S₁)
    (sim : Sim t T x y s S Q) : Sim t T x y s S (fun a w s' S' => S' = S₁ ∧ w = b ∧ Q a w s' S') := by
  intro k
  obtain ⟨K, sim⟩ := sim k
  obtain ⟨K', d⟩ := d
  refine ⟨K, ?_⟩
  generalize x.solo (s.at t k) = p at sim ⊢
  cases sim with
  | fuel => exact .fuel
  | stuck h => exact .stuck h
  | returned _ q => cases q
  | hard k h => exact .hard k h
  | @ok a b' s' S' g q h =>
    have e := (h (max K K') (max K K') (by omega) (by omega)).symm.trans (d (max K K') (max K K') (by omega) (by omega))
    cases congrArg Prod.fst e
    refine .ok g ⟨?_, rfl, q⟩ h
    have e := congrArg Prod.snd e
    cases S'; cases S₁
    simpa [St.at] using e

omit [NoCopies q] in
/-- A variable that is read, with ends around it or none, holds a value. -/
theorem read_full {e : Expr} {x : Name} (k : expr q h e = some h') (is : stripExpr e = .place (.var x)) : h.full x = some true := by
  have named {p : Place} {y : Name} {g : Held} (i : Names q h p y g) (f : Seen g y p) (is : stripPlace p = .var x) :
      h.full x = some true := by
    cases i with
    | var => rw [stripPlace] at is; cases is; exact f.elim id fun ⟨_, _, e⟩ => by cases e
    | elem => rw [stripPlace, stripPlace] at is; cases is
    | field => rw [stripPlace] at is; cases is
  cases shape k with
  | bare b =>
    cases b with
    | place =>
      obtain ⟨_, i, f⟩ := place_acc k
      rw [stripExpr] at is
      exact named i f (by simpa using is)
    | _ => rw [stripExpr] at is; cases is
  | ends b =>
    rw [ends_strip] at is
    cases b with
    | place =>
      obtain ⟨_, _, _, i, f, -⟩ := place_ends k
      rw [stripExpr] at is
      exact named i (.inl f) (by simpa using is)
    | _ => rw [stripExpr] at is; cases is
  | twice kn =>
    rw [ends_strip, ends_strip, stripExpr] at is
    obtain ⟨_, -, k, -⟩ := place_twice kn k
    obtain ⟨_, _, _, i, f, -⟩ := place_ends k
    exact named i (.inl f) (by simpa using is)

theorem returnStep {n : Nat} (E : ExprOk q n) {e : Expr} (k : expr q h e = some h') (k' :
    Ended.ends κ.exit h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (evalReturn q (n + 1) env e) (fun N => evalReturn (stripProgram q) (N + 1) env (stripExpr e)) s S (Back κ s.store S.store) := by
  have back : ∀ {w : Value} {s' S' : St}, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store →
      Back κ s.store S.store (.value w) (.value w) s' S' := fun g fl m =>
    ⟨.of m.grown m.grown', _, rfl, rfl, fl, Ctx.ends i m.scope k', m.frame sc i f⟩
  have sim := (E (t := t) (T := T) true true k g sc)
  by_cases isL : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := isL
    obtain ⟨rfl, held'⟩ := read_some (by simpa only [expr] using k)
    obtain ⟨b, v, at1, cell⟩ := sc.at1 held'
    rw [stripExpr, stripPlace, evalReturn_var at1.look]
    simp only [evalReturn_var at1.look]
    obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1
    refine Sim.level (Sim.apart (ownFromVar (prog := q) (s := s) ⟨at1.look, at1.path, at1.kept, cell⟩ n) D fun a st ⟨e, p⟩ => ?_)
    subst e
    exact ⟨⟨g.output, g.system, p.size.trans (g.size.trans P.size.symm), p.plain g.left, P.plain g.right⟩,
      Purged.back i.owned (back g at1.flat (.refl sc)) p P⟩
  · rw [evalReturn_other fun x e => isL ⟨x, e⟩]
    by_cases isR : ∃ x, stripExpr e = .place (.var x)
    · obtain ⟨x, is⟩ := isR
      obtain ⟨b, v, at1, -⟩ := sc.at1 (read_full k is)
      rw [is] at sim ⊢
      simp only [evalReturn_var at1.look]
      obtain ⟨St', D, P⟩ := detFromVar (T := T) (prog := stripProgram q) (S := S) at1
      have same := detVar (T := T) at1 (prog := stripProgram q) true
      have sim' := sim.known same
      refine Sim.level (Sim.skipRight (g := fun N _ => fromVar (stripProgram q) N env b) same (sim'.bind
        fun a w s' S' g' ⟨e, e₁, e', fl, m⟩ => ?_))
      subst e e₁ e'
      rw [movedFrom_still]
      simp only [pure_bind]
      refine Sim.apart (P := fun a st => a = .value _ ∧ st = s') (.pure ⟨rfl, rfl⟩) D fun a st ⟨e, e'⟩ => ?_
      subst e
      cases (congrArg St.store e' : st = _)
      exact ⟨⟨g'.output, g'.system, g'.size.trans P.size.symm, g'.left, P.plain g'.right⟩,
        Purged.back i.owned (back g' fl m) .refl P⟩
    · simp only [evalReturn_other fun x e => isR ⟨x, e⟩]
      refine Sim.level (sim.bind fun v w s' S' g' ⟨e, fl, m⟩ => ?_)
      subst e
      simp only [movedFrom_still, pure_bind]
      exact .pure g' (back g' fl m)

/-- `return` with a value. -/
theorem retSome {n : Nat} (E : ∀ m ≤ n, ExprOk q m) {e : Expr} (no : (Stmt.ret (some e)).unmade? = none)
    (no' : (Stmt.ret (some (stripExpr e))).unmade? = none) (k : expr q h e = some h') (k' : Ended.ends κ.exit h' = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.ret (some e))) (fun N => execStmt (stripProgram q) (N + 1) false env (.ret (some (stripExpr e)))) s S
      (Left κ none env s.store S.store) (Back κ s.store S.store) := by
  simp only [execStmt, no, no', returnStmt, Bool.false_eq_true, ite_false]
  refine Sim.level ?_
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    refine Sim.succ ?_
    refine Sim.bind (Sim.noReturn (returnStep (E n (by omega)) k k' g sc i f)) fun r r' s' S' g' b => ?_
    exact .throwReturned g' b

end MojoGrimoire.Soundness.Ended
