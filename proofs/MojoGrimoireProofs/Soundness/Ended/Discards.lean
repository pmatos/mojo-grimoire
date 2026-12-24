import MojoGrimoireProofs.Soundness.Ended.Branches

/-!
The statements that only the explicit run has, which end a variable, and the
values that it drops at once where the other run stores them.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {c : Nat} {κ : Ctx}
  {α β γ δ : Type}

/-! # Statements that only the explicit run has -/

theorem Own.unwind {k : Nat} {step : EvalM Env} {P : Env → St → Prop} (own : Own t k step s P) {release : Env → EvalM Unit}
    {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt} {rest : List Stmt} :
    Own t k (unwindStep env release destroy drop st rest step) s P := by
  intro d
  have := own d
  rw [run_unwind_other (step := step)]
  · exact this
  · intro r m e
    rcases this with ⟨m, e'⟩ | ⟨a, st, e', -⟩ <;> rw [e'] at e <;> cases e
  · intro r m e
    rcases this with ⟨m, e'⟩ | ⟨a, st, e', -⟩ <;> rw [e'] at e <;> cases e

theorem Sim.unwindLeft {step : EvalM Env} {y : EvalM β} {Q : Post Env β} {R : RetPost} (sim : Sim t T c step y s S Q)
    {release : Env → EvalM Unit}
    {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt} {rest : List Stmt} :
    Sim t T c (unwindStep env release destroy drop st rest step) y s S Q R := by
  intro d D hd
  have run := Sim.noReturn sim (R := R) d D hd
  have run' := sim d D hd
  by_cases no : (∀ r m, step.run (s.at t d) ≠ (.error (.returned r), m)) ∧ ∀ r m, step.run (s.at t d) ≠ (.error (.raised r), m)
  · rw [run_unwind_other no.1 no.2]; exact run
  · have stuck : ∃ w M, y.run (S.at T D) = (.error (.error (.stuck w)), M) := by
      generalize step.run (s.at t d) = p at no run'
      generalize y.run (S.at T D) = p' at run' ⊢
      cases run' with
      | fuel => exact absurd ⟨(by intro _ _ e; cases e), (by intro _ _ e; cases e)⟩ no
      | stuck => exact ⟨_, _, rfl⟩
      | ok => exact absurd ⟨(by intro _ _ e; cases e), (by intro _ _ e; cases e)⟩ no
      | returned g k => exact k.elim
      | @hard x _ _ k => cases x <;> first | exact k.elim | exact absurd ⟨(by intro _ _ e; cases e), (by intro _ _ e; cases e)⟩ no
    obtain ⟨w, M, e⟩ := stuck
    rw [e]; exact .stuck

/-- The statement that ends a variable. -/
theorem ownDropStmt (sc : Scope s.store S.store h env) {p : Place} (k : Ended.drop h p = some h') (n : Nat) :
    Own t 0 (execStmt q n false env (.drop p)) s fun e s' => e = env ∧ Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execStmt, Stmt.unmade?]
    have k : Ended.drops [p] h = some h' := by simp [Ended.drops, k]
    refine (Own.nested 1 (((ownDropAll sc k n).weaken (Nat.zero_le _) fun _ _ h => h).and fun _ st f => ?_)).weaken
      (Nat.zero_le _) fun _ _ h => h
    exact .pure ⟨rfl, f⟩

/-- The statement that ends a variable if it holds a value. -/
theorem ownDropPresent (sc : Scope s.store S.store h env) (all : ∀ (l : Nat) v, s.store[l]? = some v → Plain v) {x : Name} {b : Binding}
    (look : env.lookup x = some b) (hx : x ≠ "$frame") (n : Nat) :
    Own t 0 (execStmt q n false env (.dropIfPresent (.var x))) s fun e s' => e = env ∧ Cleared s.store s'.store b.ref.loc := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    obtain ⟨path, mem⟩ := sc.bound _ _ (mem_of_lookup look) hx
    obtain ⟨v, cell⟩ := sc.cell mem
    have plain := all _ _ cell
    simp only [execStmt, Stmt.unmade?, dropPresent, bind_assoc]
    refine (Own.nested 1 ((ownPlaceRef look n).and fun r st ⟨e, e'⟩ => ?_)).weaken (Nat.zero_le _) fun _ _ h => h
    subst e
    cases (congrArg St.store e' : st = _)
    refine (detInspect path cell).own.and fun v' st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    have : Own t 0 (do destroyRef b.ref (destroy q n) true; Pure.pure env) s fun e s' => e = env ∧ Cleared s.store s'.store b.ref.loc :=
      (ownDestroyRef path cell q n true (.inr ⟨plain, rfl⟩)).and fun _ st c => .pure ⟨rfl, c⟩
    rcases plain with rfl | fl
    · exact this
    · cases v' <;> first | exact fl.elim | exact this

/-! # Values that a statement drops at once -/

theorem stuck_bind {w : String} {f : α → EvalM β} : (stuck w >>= f) = stuck w := rfl

/-- What a variable gives in the other run, whether it holds a value or not. -/
theorem simVar {x : EvalM α} {P : α → Prop} (own : Own t 0 x s fun a s' => P a ∧ Fewer h h' env S.store s.store s'.store) (g : Good s S)
    (sc : Scope s.store S.store h env) {y : Name} (k : (h.lookup y).isSome = true) {N : Nat} (hN : 2 ≤ N) (st : Bool) :
    Sim t T 2 x (evalExpr prog N env (.place (.var y)) st) s S fun a w s' S' => P a ∧ Flat w ∧
    Moves h h' env s.store S.store s'.store S'.store := by
  obtain ⟨c, k⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨b, look, path, -, mem, -, hx⟩ := sc.lookup k
  have cell := Array.getElem?_eq_getElem (g.size ▸ sc.lt _ mem)
  rcases g.right _ _ cell with is | fl
  · obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    refine Sim.rightNested 1 (c := 1) (Sim.bindRight (detPlaceResult (n := N) look (by omega)) (by omega) ?_)
    simp only [Result.read, readRef, bind_assoc]
    refine Sim.bindRight (detInspect path cell) (by omega) ?_
    rw [is]
    simp only [readValue, Value.initialized]
    exact Sim.stuckRight
  · exact Sim.apart own (detVar ⟨look, path, fl, cell⟩ hN st) (by omega) fun a st ⟨p, f⟩ => ⟨f.good g rfl rfl, p, fl, f.moves⟩

/-- The result of an expression beside its value in the other run. -/
theorem valueSim {n N : Nat} (E : ∀ m < n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) (hN : 8 * n + 4 ≤ N) {e : Expr} (st st' : Bool)
    (k : expr q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T 4 (evalResult q n env e false st) (evalExpr (stripProgram q) N env (stripExpr e) st') s S (ResQ h h' env s S) := by
  by_cases nc : isCall (stripExpr e) = false
  · cases n with
    | zero => exact Sim.fuel
    | succ n =>
      obtain ⟨X, eq, body⟩ := resultBody (E n (by omega)).1 (E n (by omega)).2 (N := N) (by omega) false st st' k nc g sc (t := t) (T := T)
      rw [eq]
      exact .leftNested 1 (body.more (by omega))
  · obtain ⟨f, args, is, -⟩ := call_shape k (by simpa using nc)
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have sim := (Rs (N := N) (by omega) false st st' k g sc (t := t) (T := T)).more (c' := 3) (Nat.zero_le _)
    rw [is] at sim ⊢
    rw [evalExpr_call]
    refine Sim.rightNested 1 (c := 3) ?_
    have : Sim t T 3 (evalResult q n env e false st >>= Pure.pure) (valueOf (stripProgram q) N env (evalResult
        (stripProgram q) N env (.call f (stripExprs args)) false st')) s S
        (ResQ h h' env s S) := sim.bind fun r r' s' S' g' ⟨w, e, e', fl, m⟩ => by
      subst e e'
      exact .pure g' ⟨rfl, fl, m⟩
    simpa using this

theorem ownInt (n : Nat) (st : Bool) : Own t 0 (evalExpr prog n env (.int 0) st) s fun v s' => v = .intLit 0 ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact (Own.nested 1 (P := fun v s' => v = .intLit 0 ∧ s' = s) (.pure ⟨rfl, rfl⟩)).weaken (Nat.zero_le _) fun _ _ h => h

/-- The ends around a value that is not read. -/
theorem ownEndsAlone (sc : Scope s.store S.store h env) {pre early post : List Place} (k : drops
    (pre ++ early ++ post) h = some h') (n : Nat) :
    Own t 0 (evalResult q n env (.withDrops (.int 0) pre early post)) s fun _ s' => Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, evalReleased]
    refine (Own.nested 1 ((ownInt n false).and fun v st ⟨e, e'⟩ => ?_)).weaken (Nat.zero_le _) fun _ _ h => h
    cases (congrArg St.store e' : st = _)
    exact ((ownDropAll sc k n).weaken (Nat.zero_le _) fun _ _ h => h).and fun _ st f => .pure f

theorem discardWith_other {resolve : Place → EvalM Result} {result : Expr → EvalM Result} {destroy : Value → EvalM Unit} {e : Expr}
    (no : ∀ x, e ≠ .place x) (no' : ∀ x pre early post, e ≠ .withDrops (.place x) pre early post) :
    discardWith resolve result destroy e = (do if let .value v ← result e then destroy v) := by
  unfold discardWith
  split
  · exact absurd rfl (no _)
  · exact absurd rfl (no' _ _ _ _)
  · rfl

/-- A value that is not stored, beside the value that the other run stores. -/
theorem discardStep {n N : Nat} (E : ∀ m < n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) (hN : 8 * n + 4 ≤ N) {e : Expr} (st' : Bool)
    (k : Ended.discard q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T 4 (execStmt q (n + 1) false env (.discard e)) (evalExpr (stripProgram q) N env (stripExpr e) st') s S
      fun a w s' S' => a = env ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store := by
  simp only [execStmt, Stmt.unmade?]
  by_cases isV : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := isV
    simp only [Ended.discard, Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨k, rfl⟩ := k
    obtain ⟨c, k'⟩ := Option.isSome_iff_exists.mp k
    obtain ⟨b, look, -⟩ := sc.lookup k'
    rw [stripExpr, stripPlace]
    refine (simVar (P := fun a => a = env) ?_ g sc k (by omega) st').more (by omega)
    refine (Own.nested 1 (k := 0) ?_).weaken (Nat.zero_le _) fun _ _ h => h
    simp only [discardWith, bind_assoc, pure_bind]
    exact (ownPlaceResult look n).and fun _ st ⟨_, e⟩ => by
      cases (congrArg St.store e : st = _)
      exact .pure ⟨rfl, .refl sc⟩
  by_cases isW : ∃ x pre early post, e = .withDrops (.place (.var x)) pre early post
  · obtain ⟨x, pre, early, post, rfl⟩ := isW
    simp only [Ended.discard, Option.ite_none_right_eq_some] at k
    obtain ⟨k, k'⟩ := k
    obtain ⟨c, kc⟩ := Option.isSome_iff_exists.mp k
    obtain ⟨b, look, -⟩ := sc.lookup kc
    rw [stripExpr, stripExpr, stripPlace]
    refine (simVar (P := fun a => a = env) ?_ g sc k (by omega) st').more (by omega)
    refine (Own.nested 1 (k := 0) ?_).weaken (Nat.zero_le _) fun _ _ h => h
    simp only [discardWith, bind_assoc]
    refine (ownPlaceResult look n).and fun _ st ⟨_, e⟩ => ?_
    cases (congrArg St.store e : st = _)
    simp only [Functor.discard, LawfulFunctor.map_const, Function.comp, bind_map_left]
    exact (ownEndsAlone sc k' n).and fun _ st f => .pure ⟨rfl, f⟩
  have k' : expr q h e = some h' := by
    unfold Ended.discard at k
    split at k
    · exact absurd ⟨_, rfl⟩ isV
    · exact absurd ⟨_, _, _, _, rfl⟩ isW
    · exact k
  rw [discardWith_other]
  · refine .leftNested 1 (Sim.more (c := 4) ?_ (by omega))
    rw [bind_assoc]
    refine (valueSim E Rs hN false st' k' g sc).thenLeft fun r w s' S' g' ⟨e, fl, m⟩ => ⟨0, ?_⟩
    subst e
    exact ((fl.ownDestroy q n).weaken (Nat.zero_le _) fun _ _ h => h).and fun _ st e => by
      cases (congrArg St.store e : st = _)
      exact .pure ⟨g', rfl, fl, m⟩
  · rintro (x | _ | _ | _ | _) rfl
    · exact isV ⟨_, rfl⟩
    all_goals simp [expr] at k'
  · rintro (x | _ | _ | _ | _) _ _ _ rfl
    · exact isW ⟨_, _, _, _, rfl⟩
    all_goals simp [expr] at k'

end MojoGrimoire.Soundness.Ended
