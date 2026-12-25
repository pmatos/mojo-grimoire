import MojoGrimoireProofs.Soundness.Ended.Literals

/-!
The evaluator of values: `not`, the tests of conditions and the unary operators,
and every expression from those below it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- `not` and the test of a condition, whose operand may be a place that is read where it stands. -/
theorem testStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) {op : UnOp} {a : Expr}
    (is : op = .not ∨ op = .truth) (acc : expr q h a = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (st st' : Bool) :
    Sim t T (evalExpr q (n + 1) env (.unary op a) st) (fun N => evalExpr (stripProgram q) (N + 1) env (.unary op (stripExpr a)) st') s S
      (ValQ h h' env s S) := by
  have cast : ∀ t, op ≠ .cast t := by intro t e; subst e; rcases is with e | e <;> cases e
  have tested : ∀ {prog : Program} {m : Nat} {b : Expr} {st : Bool}, (∀ p, b ≠ .place p) → evalExpr prog (m + 1) env (.unary op b) st =
      nested 1 (do testedResult op (← evalResult prog m env b) fun v => destroy prog m v) := by
    intro prog m b st no
    rcases is with rfl | rfl <;> cases b with
    | place p => exact absurd rfl (no p)
    | _ => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]
  have read : ∀ {prog : Program} {m : Nat} {p : Place} {st : Bool}, evalExpr prog (m + 1) env (.unary op (.place p)) st =
      nested 1 (readAt prog m env p >>= unary op) := by
    intro prog m x st
    rcases is with rfl | rfl <;> simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic, bind_assoc, readAt]
  by_cases place : ∃ p, stripExpr a = .place p
  · obtain ⟨p, is⟩ := place
    rw [is]
    simp only [read]
    by_cases same : ∃ p, a = .place p
    · obtain ⟨p', rfl⟩ := same
      rw [stripExpr] at is
      cases is
      obtain ⟨x, is, k⟩ := place_acc acc
      rw [read]
      refine Sim.nested 1 1 ((simRead (fun m hm => (E m (Nat.le_of_lt hm)).1) is k g sc).bind fun v w s' S' g ⟨e, f, m⟩ => ?_)
      subst e
      exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
    · rw [tested fun p e => same ⟨p, e⟩]
      refine .leftNested 1 (.rightNested 1 ?_)
      cases n with
      | zero => exact .fuel
      | succ n =>
      obtain ⟨X, eq, res⟩ := resultBody (t := t) (T := T) (fun m hm => (E m (by omega)).1) (E n (by omega)).2 false false false nofun acc
        (by rw [is]; rfl) g sc
      rw [eq]
      rw [is] at res
      refine (res.placeLeft.leftNested 1).bind fun r w s' S' g ⟨e, f, m⟩ => ?_
      subst e
      refine (Sim.still (Q := fun v w s₁ S₁ => v = w ∧ Flat v ∧ s₁ = s' ∧ S₁ = S') g (still_unary cast f) fun w _ f =>
        ⟨rfl, f, rfl, rfl⟩).thenLeft
        fun v w' s₁ S₁ g ⟨e, f', e₁, e₂⟩ => ?_
      subst e e₁ e₂
      refine (f.ownDestroy q (n + 1)).and fun _ st eq => ?_
      rw [eq]
      exact .pure ⟨g, rfl, f', m⟩
  · have no : ∀ p, stripExpr a ≠ .place p := fun p e => place ⟨p, e⟩
    have no' : ∀ p, a ≠ .place p := by intro p e; subst e; exact no _ (by rw [stripExpr])
    simp only [tested no, tested no']
    refine Sim.leftNested 1 (Sim.rightNested 1 ?_)
    refine (Rs.kept _ _ acc g sc).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    refine (Sim.still (Q := fun v w s₁ S₁ => v = w ∧ Flat v ∧ s₁ = s' ∧ S₁ = S') g (still_unary cast f) fun w _ f =>
      ⟨rfl, f, rfl, rfl⟩).bind
        fun v w' s₁ S₁ g ⟨e, f', e₁, e₂⟩ => ?_
    subst e e₁ e₂
    refine Sim.bindLeft (f.ownDestroy q n) fun _ st eq => ?_
    rw [eq]
    exact Sim.bindRight (f.detDestroy _) (.pure g ⟨rfl, f', m⟩)

/-- What tests a result and what applies `~` to one. -/
theorem unaryStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) {op : UnOp} {a : Expr}
    (acc : expr q h (.unary op a) = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (st st' : Bool) :
    Sim t T (evalExpr q (n + 1) env (.unary op a) st) (fun N => evalExpr (stripProgram q) (N + 1) env (.unary op (stripExpr a)) st') s S
      (ValQ h h' env s S) := by
  obtain ⟨cast, acc'⟩ := unary_acc acc
  clear acc
  have direct (st st' : Bool) : Sim t T (do unary op (← evalExpr q n env a st)) (fun N => do unary op (← evalExpr
      (stripProgram q) N env (stripExpr a) st'))
      s S (ValQ h h' env s S) := by
    refine ((E n (Nat.le_refl _)).1 st st' acc' g sc).bind fun v w s' S' g ⟨e, f, m⟩ => ?_
    subst e
    exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
  have after {f : Result → EvalM Value} {f' : Nat → Result → EvalM Value}
      (same : ∀ {v : Value} {s' S' : St}, Good s' S' → Moves h h' env s.store S.store s'.store S'.store → Flat v →
        Sim t T (f (.value v)) (fun N => f' N (.value v)) s' S' (ValQ h h' env s S)) :
      Sim t T (do f (← evalResult q n env a)) (fun N => do f' N (← evalResult (stripProgram q) N env (stripExpr a))) s S (ValQ h h' env s S) := by
    refine (Rs.kept _ _ acc' g sc).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact same g m f
  cases op with
  | cast t => exact absurd rfl (cast t)
  | neg | pos =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]
    exact (direct _ _).nested 1 1
  | invert =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    refine Sim.nested 1 1 (after fun g m f => ?_)
    simp only [f.inverted]
    exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
  | not | truth =>
    exact testStep E Rs (by simp) acc' g sc st st'

/-- The values of expressions, from those below. -/
theorem exprStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) (O : OperandOk q n) (Ls : LiteralOk q n) : ExprOk q (n + 1) := by
  intro env h h' e s S t T st st' acc g sc
  refine Sim.succ ?_
  have wrapped {x : EvalM Result} (sim : Sim t T x (fun N => evalExpr (stripProgram q) (N + 1) env
      (stripExpr e) st') s S (ResQ h h' env s S)) :
      Sim t T (valueOf q n env x) (fun N => evalExpr (stripProgram q) (N + 1) env (stripExpr e) st') s S (ValQ h h' env s S) := by
    refine sim.thenLeft fun r w s' S' g ⟨e, f, m⟩ => ?_
    subst e
    exact .pure ⟨g, rfl, f, m⟩
  have called {x : EvalM Result} {y : Nat → EvalM Result} (sim : Sim t T x y s S (RessQ h h' env s S)) :
      Sim t T (valueOf q n env x) (fun N => valueOf (stripProgram q) N env (y N)) s S (ValQ h h' env s S) := by
    refine sim.bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact .pure g ⟨rfl, f, m⟩
  have ended {a : Expr} {pre early post : List Place} (is : e = .withDrops a pre early post) :
      Sim t T (evalExpr q (n + 1) env e st) (fun N => evalExpr (stripProgram q) (N + 1) env (stripExpr e) st') s S (ValQ h h' env s S) := by
    have left := evalExpr_ends (is ▸ acc) q n env st
    rw [← is] at left
    rw [left]
    by_cases nc : isCall (stripExpr e) = false
    · refine .leftNested 1 (wrapped ?_)
      cases n with
      | zero => exact .fuel
      | succ n =>
        obtain ⟨X, eq, body⟩ := resultBody (fun m hm => (E m (by omega)).1) (E n (by omega)).2 false st st' nofun acc nc g sc (t := t) (T := T)
        rw [eq]
        exact .leftNested 1 body.up
    · obtain ⟨a, is, strip, -⟩ := call_shape acc (by simpa using nc)
      have := Rs.kept st st' acc g sc (t := t) (T := T)
      rw [strip] at this ⊢
      simp only [evalExpr_call is.strip]
      exact (called this).nested 1 1
  cases shape acc with
  | ends => exact ended rfl
  | twice => exact ended rfl
  | bare b =>
  cases b with
  | int k =>
    simp only [expr] at acc; cases acc
    simp only [stripExpr, evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact Sim.nested 1 1 (.pure g ⟨rfl, flat_intLit, .refl sc⟩)
  | bool k =>
    simp only [expr] at acc; cases acc
    simp only [stripExpr, evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact Sim.nested 1 1 (.pure g ⟨rfl, flat_bool, .refl sc⟩)
  | place =>
    obtain ⟨x, is, k⟩ := place_acc acc
    rw [stripExpr]
    simp only [evalExpr_place]
    exact Sim.nested 1 1 (simRead (fun m hm => (E m (Nat.le_of_lt hm)).1) is k g sc).owning.owningLeft
  | unary => rw [stripExpr]; exact unaryStep E Rs acc g sc st st'
  | @binary op a b =>
    rw [stripExpr]
    by_cases con : (op == .and || op == .or) = true
    · simp only [expr, con, ite_true] at acc
      have sim := (E n (Nat.le_refl _)).2 con acc g sc (t := t) (T := T)
      cases op <;> first
        | (exact absurd con (by decide))
        | (simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact sim.nested 1 1)
    · have con' : (op == .and || op == .or) = false := by simpa using con
      obtain ⟨ga, x, gb, y, ka, kb, same, ld⟩ := binary_acc con' acc
      have sim (la lb : Bool) := simBinary (t := t) (T := T) O ka kb same ld g sc la lb
      cases op <;> first
        | (exact absurd rfl con)
        | (simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
           exact .leftNested 1 (.rightNested 1 (sim _ _)))
  | @list u es =>
    simp only [expr, Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨⟨_, _⟩, k, k'⟩ := acc
    simp only [stripExpr, evalExpr, explicitBuiltinCopy, Expr.asTransfer, Bool.and_true]
    exact Sim.nested 1 1 (Ls _ _ st st' k k' g sc)
  | call =>
    have := Rs.kept st st' acc g sc (t := t) (T := T)
    obtain ⟨_, is, strip, -⟩ := call_shape acc (by rw [stripExpr]; rfl)
    rw [strip] at this ⊢
    simp only [evalExpr_call is.strip, evalExpr_call .call]
    exact (called this).nested 1 1
  | method =>
    have := Rs.kept st st' acc g sc (t := t) (T := T)
    obtain ⟨_, is, strip, -⟩ := call_shape acc (by rw [stripExpr]; rfl)
    rw [strip] at this ⊢
    simp only [evalExpr_call is.strip, evalExpr_call (.method (method_acc (by simpa only [expr] using acc)).2.2.1)]
    exact (called this).nested 1 1

end MojoGrimoire.Soundness.Ended
