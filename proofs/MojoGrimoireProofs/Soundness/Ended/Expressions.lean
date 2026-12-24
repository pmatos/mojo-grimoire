import MojoGrimoireProofs.Soundness.Ended.Literals

/-!
The evaluator of values: `not`, the tests of conditions and the unary operators,
and every expression from those below it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program}
  {α β γ δ : Type} {c : Nat} {Q : Post α β} {R : RetPost}

/-- The right side of an operator that reads the place of a variable. -/
theorem detPlace {prog : Program} {x : Name} {b : Binding} (at1 : At1 S.store env x b v) {n : Nat} (hn : 1 ≤ n) :
    Det T 1 (do (← placeResult prog n env (.var x)).read) S v S :=
  (detPlaceResult at1.look hn).bind (Det.more (detRead at1.path at1.cell at1.flat true) (Nat.zero_le 1))

/-- The other run may do anything that ends the same. -/
theorem Sim.swap {x : EvalM α} {y : EvalM β} {y' : EvalM δ} {Q' : Post α δ} {b : β} {b' : δ} {k k' : Nat} (sim : Sim t T c x y s S Q)
    (right : Det T k y S b S') (right' : Det T k' y' S b' S') (conv : ∀ a s', Q a b s' S' → Q' a b' s' S') :
    Sim t T k' x y' s S Q' := by
  intro d D hd
  have := sim d (8 * d + c + k) (by omega)
  rw [right _ (by omega)] at this
  rw [right' _ (by omega)]
  generalize x.run (s.at t d) = p at this ⊢
  generalize e : (Except.ok b, S'.at T (8 * d + c + k)) = r at this
  cases this with
  | fuel => exact .fuel
  | stuck => cases e
  | @ok _ _ _ S₂ g h =>
    have e₁ := congrArg (fun p => p.2.store) e
    have e₂ := congrArg (fun p => p.2.output) e
    have e₃ := congrArg (fun p => p.2.system) e
    have : S' = S₂ := by cases S'; cases S₂; simp_all [St.at]
    subst this
    cases congrArg Prod.fst e
    exact .ok g (conv _ _ h)
  | returned g h => cases h
  | hard h o y => cases e

/-- A variable that an expression reads, with ends around it, has a value before. -/
theorem place_read {a : Expr} {x : Name} (acc : expr q h a = some h') (is : stripExpr a = .place (.var x)) : h.lookup x = some true := by
  match a with
  | .place (.var y) =>
    rw [stripExpr, stripPlace] at is; cases is
    exact (read_some (by simpa only [expr] using acc)).2
  | .withDrops (.place (.var y)) .. =>
    rw [stripExpr, stripExpr, stripPlace] at is; cases is
    exact ends_read acc
  | .withDrops (.withDrops (.place (.var y)) a b c) .. =>
    rw [stripExpr, stripExpr, stripExpr, stripPlace] at is; cases is
    simp only [expr.eq_def q h (.withDrops (.withDrops ..) ..), Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨g', acc, -⟩ := acc
    exact ends_read acc
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .place (.deref ..) => simp [expr] at acc
  | .withDrops (.place (.field ..)) .. | .withDrops (.place (.index ..)) .. | .withDrops (.place (.transferred _)) ..
  | .withDrops (.place (.deref ..)) .. | .withDrops (.temp ..) .. | .temp .. => simp [expr] at acc
  | .withDrops (.withDrops (.place (.field ..)) ..) .. | .withDrops (.withDrops (.place (.index ..)) ..) ..
  | .withDrops (.withDrops (.place (.transferred _)) ..) .. | .withDrops (.withDrops (.place (.deref ..)) ..) ..
  | .withDrops (.withDrops (.temp ..) ..) .. | .withDrops (.withDrops (.withDrops ..) ..) .. => simp [expr] at acc
  | .int _ | .bool _ | .binary .. | .unary .. | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit ..
  | .funRef _ | .callValue .. | .call .. => simp [stripExpr] at is
  | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops (.binary ..) .. | .withDrops (.unary ..) ..
  | .withDrops (.num _) .. | .withDrops (.str _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.funRef _) ..
  | .withDrops (.callValue ..) .. | .withDrops (.call ..) .. => simp [stripExpr] at is
  | .withDrops (.withDrops (.int _) ..) .. | .withDrops (.withDrops (.bool _) ..) .. | .withDrops (.withDrops (.unary ..) ..) ..
  | .withDrops (.withDrops (.binary ..) ..) .. | .withDrops (.withDrops (.call ..) ..) ..
  | .withDrops (.withDrops (.num _) ..) .. | .withDrops (.withDrops (.str _) ..) .. | .withDrops (.withDrops (.transfer _) ..) ..
  | .withDrops (.withDrops (.copy _) ..) .. | .withDrops (.withDrops (.method ..) ..) .. | .withDrops (.withDrops (.list ..) ..) ..
  | .withDrops (.withDrops (.listInit ..) ..) .. | .withDrops (.withDrops (.funRef _) ..) .. | .withDrops (.withDrops
    (.callValue ..) ..) .. =>
    simp [stripExpr] at is

theorem detVarResult {prog : Program} {x : Name} {b : Binding} (at1 : At1 S.store env x b v) {n : Nat} (hn : 3 ≤ n) (d st : Bool) :
    Det T 3 (evalResult prog n env (.place (.var x)) d st) S (.value v) S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
  exact Det.nested 1 (k := 2) ((detVar at1 (by omega) st).bind .pure)

/-- `not` and the test of a condition, whose operand may be a place that is read where it stands. -/
theorem testStep {n N : Nat} (Rs : ResultOk q n) (hN : 8 * n + 4 ≤ N) {op : UnOp} {a : Expr}
    (is : op = .not ∨ op = .truth) (acc : expr q h a = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (st st' : Bool) :
    Sim t T 0 (evalExpr q (n + 1) env (.unary op a) st) (evalExpr (stripProgram q) (N + 1) env (.unary op (stripExpr a)) st') s S
      (ValQ h h' env s S) := by
  have cast : ∀ t, op ≠ .cast t := by intro t e; subst e; rcases is with e | e <;> cases e
  have tested : ∀ {prog : Program} {m : Nat} {b : Expr} {st : Bool}, (∀ p, b ≠ .place p) → evalExpr prog (m + 1) env (.unary op b) st =
      nested 1 (do testedResult op (← evalResult prog m env b) fun v => destroy prog m v) := by
    intro prog m b st no
    rcases is with rfl | rfl <;> cases b with
    | place p => exact absurd rfl (no p)
    | _ => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]
  have read : ∀ {prog : Program} {m : Nat} {x : Name} {st : Bool}, evalExpr prog (m + 1) env (.unary op (.place (.var x))) st =
      nested 1 ((do (← placeResult prog m env (.var x)).read) >>= unary op) := by
    intro prog m x st
    rcases is with rfl | rfl <;> simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic, bind_assoc]
  have finish : ∀ {x : EvalM Value} {y : EvalM Value}, Sim t T 7 x y s S (ValQ h h' env s S) →
      Sim t T 7 (x >>= unary op) (y >>= unary op) s S (ValQ h h' env s S) := by
    intro x y sim
    refine sim.bind fun v w s' S' g ⟨e, f, m⟩ => ?_
    subst e
    exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
  by_cases place : ∃ x, stripExpr a = .place (.var x)
  · obtain ⟨x, is⟩ := place
    obtain ⟨b, v, at1, cell⟩ := sc.at1 (place_read acc is)
    rw [is, read]
    by_cases same : a = .place (.var x)
    · subst same
      obtain ⟨rfl, -⟩ := read_some (by simpa only [expr] using acc)
      rw [read]
      refine .leftNested 1 (.rightNested 1 (c := 7) (finish ?_))
      refine Sim.apart (P := fun w s' => w = v ∧ s' = s) ((ownPlaceResult at1.look n).and fun r st eq => ?_)
        (detPlace at1 (by omega)) (by omega) fun a st ⟨e, e'⟩ => ?_
      · obtain ⟨rfl, eq⟩ := eq
        rw [eq]
        exact (detRead at1.path cell at1.flat true).own.weaken (Nat.le_refl _) fun _ _ h => h
      · rw [e']; exact ⟨g, e, e ▸ at1.flat, .refl sc⟩
    · rw [tested (by
        intro p e; subst e; rw [stripExpr] at is
        cases p <;> simp only [stripPlace, Expr.place.injEq, Place.var.injEq, reduceCtorEq] at is
        subst is; exact same rfl)]
      refine .leftNested 1 (.rightNested 1 (c := 7) ?_)
      have res := Rs (N := N) (by omega) false false false acc g sc (t := t) (T := T)
      rw [is] at res
      have res := res.swap (Q' := ResQ h h' env s S) (detVarResult at1 (by omega) false false) (detPlace (prog :=
          stripProgram q) at1 (n := N) (by omega))
        fun a s' ⟨w, e, e', f, m⟩ => by cases e'; exact ⟨e, f, m⟩
      refine (res.more (by omega)).bind fun r w s' S' g ⟨e, f, m⟩ => ?_
      subst e
      refine (Sim.still (Q := fun v w s₁ S₁ => v = w ∧ Flat v ∧ s₁ = s' ∧ S₁ = S') g (still_unary cast f) fun w _ f =>
        ⟨rfl, f, rfl, rfl⟩).thenLeft
        fun v w' s₁ S₁ g ⟨e, f', e₁, e₂⟩ => ⟨0, ?_⟩
      subst e e₁ e₂
      refine (f.ownDestroy q n).and fun _ st eq => ?_
      rw [eq]
      exact .pure ⟨g, rfl, f', m⟩
  · have no : ∀ p, stripExpr a ≠ .place p := by
      intro p e
      have := bare acc
      rw [e] at this
      cases this
      exact place ⟨_, e⟩
    have no' : ∀ p, a ≠ .place p := by intro p e; subst e; exact no _ (by rw [stripExpr])
    rw [tested no, tested no']
    refine Sim.leftNested 1 (Sim.rightNested 1 (c := 7) ?_)
    refine ((Rs (by omega) _ _ _ acc g sc).more (Nat.zero_le _)).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    refine (Sim.still (Q := fun v w s₁ S₁ => v = w ∧ Flat v ∧ s₁ = s' ∧ S₁ = S') g (still_unary cast f) fun w _ f =>
      ⟨rfl, f, rfl, rfl⟩).bind
        fun v w' s₁ S₁ g ⟨e, f', e₁, e₂⟩ => ?_
    subst e e₁ e₂
    refine Sim.bindLeft (f.ownDestroy q n) fun _ st eq => ?_
    rw [eq]
    exact Sim.bindRight (f.detDestroy _ (by omega)) (by omega) (.pure g ⟨rfl, f', m⟩)

/-- What tests a result and what applies `~` to one. -/
theorem unaryStep {n N : Nat} (E : ExprOk q n) (Rs : ResultOk q n) (hN : 8 * n + 4 ≤ N) {op : UnOp} {a : Expr}
    (acc : expr q h (.unary op a) = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (st st' : Bool) :
    Sim t T 0 (evalExpr q (n + 1) env (.unary op a) st) (evalExpr (stripProgram q) (N + 1) env (.unary op (stripExpr a)) st') s S
      (ValQ h h' env s S) := by
  obtain ⟨cast, acc'⟩ := unary_acc acc
  clear acc
  have direct (st st' : Bool) : Sim t T 0 (do unary op (← evalExpr q n env a st)) (do unary op (← evalExpr
      (stripProgram q) N env (stripExpr a) st'))
      s S (ValQ h h' env s S) := by
    refine (E (by omega) st st' acc' g sc).bind fun v w s' S' g ⟨e, f, m⟩ => ?_
    subst e
    exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
  have after {f : Result → EvalM Value} {f' : Result → EvalM Value}
      (same : ∀ {v : Value} {s' S' : St}, Good s' S' → Moves h h' env s.store S.store s'.store S'.store → Flat v →
        Sim t T 0 (f (.value v)) (f' (.value v)) s' S' (ValQ h h' env s S)) :
      Sim t T 0 (do f (← evalResult q n env a)) (do f' (← evalResult (stripProgram q) N env (stripExpr a))) s S (ValQ h h' env s S) := by
    refine (Rs (by omega) _ _ _ acc' g sc).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact same g m f
  cases op with
  | cast t => exact absurd rfl (cast t)
  | neg | pos =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]
    exact (direct _ _).nested 1 1 (by omega)
  | invert =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    refine Sim.nested 1 1 (by omega) (after fun g m f => ?_)
    rw [f.inverted, f.inverted]
    exact .still g (still_unary cast f) fun w _ f => ⟨rfl, f, m⟩
  | not | truth =>
    exact testStep Rs hN (by simp) acc' g sc st st'

/-- The values of expressions, from those below. -/
theorem exprStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) (O : OperandOk q n) : ExprOk q (n + 1) := by
  intro N hN env h h' e s S t T st st' acc g sc
  obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have wrapped {x : EvalM Result} {k : Nat} (sim : Sim t T k x (evalExpr (stripProgram q) (N + 1) env
      (stripExpr e) st') s S (ResQ h h' env s S)) :
      Sim t T k (valueOf q n env x) (evalExpr (stripProgram q) (N + 1) env (stripExpr e) st') s S (ValQ h h' env s S) := by
    refine sim.thenLeft fun r w s' S' g ⟨e, f, m⟩ => ⟨0, ?_⟩
    subst e
    exact .pure ⟨g, rfl, f, m⟩
  have called {x y : EvalM Result} (sim : Sim t T 0 x y s S (RessQ h h' env s S)) :
      Sim t T 0 (valueOf q n env x) (valueOf (stripProgram q) N env y) s S (ValQ h h' env s S) := by
    refine sim.bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact .pure g ⟨rfl, f, m⟩
  have ended {a : Expr} {pre early post : List Place} (is : e = .withDrops a pre early post) :
      Sim t T 0 (evalExpr q (n + 1) env e st) (evalExpr (stripProgram q) (N + 1) env (stripExpr e) st') s S (ValQ h h' env s S) := by
    have left := evalExpr_ends (is ▸ acc) q n env st
    rw [← is] at left
    rw [left]
    by_cases nc : isCall (stripExpr e) = false
    · refine .leftNested 1 (wrapped ?_)
      cases n with
      | zero => exact .fuel
      | succ n =>
        obtain ⟨X, eq, body⟩ := resultBody (E n (by omega)).1 (E n (by omega)).2 (N := N + 1)
            (by omega) false st st' acc nc g sc (t := t) (T := T)
        rw [eq]
        exact .leftNested 1 (body.more (by omega))
    · obtain ⟨f, args, strip, -⟩ := call_shape acc (by simpa using nc)
      have := Rs (N := N) (by omega) false st st' acc g sc (t := t) (T := T)
      rw [strip] at this ⊢
      rw [evalExpr_call]
      exact (called this).nested 1 1 (by omega)
  match e with
  | .int k =>
    simp only [expr] at acc; cases acc
    simp only [stripExpr, evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact Sim.nested 1 1 (by omega) (.pure g ⟨rfl, trivial, .refl sc⟩)
  | .bool k =>
    simp only [expr] at acc; cases acc
    simp only [stripExpr, evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact Sim.nested 1 1 (by omega) (.pure g ⟨rfl, trivial, .refl sc⟩)
  | .place (.var x) =>
    rw [stripExpr, stripPlace]
    have acc : Ended.read x h = some h' := by simpa only [expr] using acc
    obtain ⟨rfl, k⟩ := read_some acc
    obtain ⟨b, v, at1, cell⟩ := sc.at1 k
    have own : Own t 1 (evalExpr q (n + 1) env (.place (.var x)) st) s fun w s' => w = v ∧ s' = s := by
      simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
      refine (Own.nested 1 (k := 0) ?_).weaken (by omega) fun _ _ h => h
      refine (ownPlaceResult at1.look n).and fun r st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      rw [eq]
      refine (detRead at1.path cell at1.flat true).own.and fun w st' eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      rw [at1.flat.copied]
      exact .pure ⟨rfl, eq⟩
    refine Sim.apart own (detVar at1 (by omega) st') (by omega) fun a st ⟨e, e'⟩ => ?_
    rw [e']
    exact ⟨g, e, e ▸ at1.flat, .refl sc⟩
  | .unary op a => rw [stripExpr]; exact unaryStep (E n (Nat.le_refl _)).1 Rs (by omega) acc g sc st st'
  | .binary op a b =>
    rw [stripExpr]
    by_cases con : (op == .and || op == .or) = true
    · simp only [expr, con, ite_true] at acc
      have sim := (E n (Nat.le_refl _)).2 (N := N) (by omega) con acc g sc (t := t) (T := T)
      cases op <;> first
        | (exact absurd con (by decide))
        | (simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact sim.nested 1 1 (by omega))
    · have con' : (op == .and || op == .or) = false := by simpa using con
      obtain ⟨ga, x, gb, y, ka, kb, same, ld⟩ := binary_acc con' acc
      have sim (la lb : Bool) := simBinary (t := t) (T := T) O (N := N) (by omega) ka kb same ld g sc la lb
      cases op <;> first
        | (exact absurd rfl con)
        | (simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
           exact .leftNested 1 (.rightNested 1 (c := 7) ((sim _ _).more (by omega))))
  | .call f args =>
    have := Rs (N := N) (by omega) false st st' acc g sc (t := t) (T := T)
    rw [stripExpr] at this ⊢
    rw [evalExpr_call, evalExpr_call]
    exact (called this).nested 1 1 (by omega)
  | .withDrops a pre early post => exact ended rfl
  | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
  | .place (.field ..) | .place (.index ..) | .place (.transferred ..) | .place (.deref ..) => simp [expr] at acc

end MojoGrimoire.Soundness.Ended
