import MojoGrimoireProofs.Soundness.Ended.Results

/-!
The value of an expression of literals and operators, which every run gives, and
the operators on two operands.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What the evaluator of values does with a result. -/
abbrev valueOf (prog : Program) (n : Nat) (env : Env) (x : EvalM Result) : EvalM Value := do
  (← x).taken (copied prog n (evaluators prog n env))

theorem evalExpr_call {prog : Program} {a : Expr} (is : Called a) (n : Nat) (env : Env) (st : Bool) :
    evalExpr prog (n + 1) env a st = nested 1 (valueOf prog n env (evalResult prog n env a false st)) := by
  simp only [evalExpr, is.explicit, valueOf]
  cases is <;> rfl

omit [NoCopies q] in
/-- An expression with ends that the check accepts is evaluated as it is written. -/
theorem ends_explicit {a : Expr} {pre early post : List Place} (acc : expr q h (.withDrops a pre early post) = some h')
    (prog : Program) (env : Env) : explicitBuiltinCopy prog env (.withDrops a pre early post) = .withDrops a pre early post := by
  cases shape acc with
  | bare b => cases b
  | twice is =>
    obtain ⟨_, -, acc, -⟩ := place_twice is acc
    exact twice_explicit acc prog env
  | ends b =>
    cases b with
    | place is =>
      obtain ⟨_, _, _, -, -, -, -, -, same⟩ := place_ends acc
      exact same prog env
    | call | method => exact calls_explicit (h' := h') (by simpa only [expr, calls] using acc) prog env
    | _ => rfl

omit [NoCopies q] in
theorem evalExpr_ends {a : Expr} {pre early post : List Place} (acc : expr q h (.withDrops a pre early post) = some h')
    (prog : Program) (n : Nat) (env : Env) (st : Bool) : evalExpr prog (n + 1) env (.withDrops a pre early post) st =
      nested 1 (valueOf prog n env (evalResult prog n env (.withDrops a pre early post) false st)) := by
  simp only [evalExpr, ends_explicit acc, valueOf]

/-- The two operands of an operator and the operator. -/
theorem simBinary {n : Nat} (O : OperandOk q n) {op : BinOp} {a b : Expr} {ga gb : Held} {x y : Option Late}
    (ka : operand q h a = some (ga, x)) (kb : operand q ga b = some (gb, y)) (con : constantExpr
    (.binary op a b) = constantExpr (.binary op (stripExpr a) (stripExpr b)))
    (ld : loads [x, y] gb = some h') (g : Good s S) (sc : Scope s.store S.store h env) (la lb : Bool) :
    Sim t T (do
        let x ← evalOperand q n env a
        let y ← evalOperand q n env b
        let (x, y) ← loadPair (loadGetter q n env) (loadOperand q n env) la x y
        binary op x y fun _ => constantExpr (.binary op a b))
      (fun N => do
        let x ← evalOperand (stripProgram q) N env (stripExpr a)
        let y ← evalOperand (stripProgram q) N env (stripExpr b)
        let (x, y) ← loadPair (loadGetter (stripProgram q) N env) (loadOperand (stripProgram q) N env) lb x y
        binary op x y fun _ => constantExpr (.binary op (stripExpr a) (stripExpr b))) s S (ValQ h h' env s S) := by
  refine (O ka g sc).bind fun o O₁ s₁ S₁ g₁ ⟨p, m⟩ => ?_
  refine (O kb g₁ m.scope).bind fun o' O' s₂ S₂ g₂ ⟨p', m'⟩ => ?_
  have p := p.move m'
  simp only [loadPair_two p.ranks.1 p'.ranks.1, loadPair_two p.ranks.2.1 p'.ranks.2.1, bind_assoc, pure_bind]
  simp only [loads_cons, Option.bind_eq_some_iff] at ld
  obtain ⟨h₁, k₁, h₂, k₂, k₃⟩ := ld
  cases k₃
  refine (simLoad g₂ m'.scope p k₁ n).bind fun v w s₃ S₃ g₃ ⟨e, fl, e', f⟩ => ?_
  subst e e'
  refine (simLoad g₃ f.scope (p'.grown f.grown) k₂ n).bind fun v' w s₄ S₄ g₄ ⟨e, fl', e', f'⟩ => ?_
  subst e e'
  rw [con]
  have f := f.trans f'
  exact Sim.still g₄ (still_binary op fl fl' _) fun v _ flat => ⟨rfl, flat, (m.trans m').trans f.moves⟩

/-! # Literals -/

/-- Whatever `x` gives meets `P`. -/
def Gets (x : EvalM α) (P : α → Prop) : Prop := ∀ m a m', x.solo m = (.ok a, m') → P a

theorem Gets.pure {a : α} {P : α → Prop} (h : P a) : Gets (Pure.pure a : EvalM α) P := by
  intro m b m' e; cases e; exact h

theorem Gets.fail {e : RunError} {P : α → Prop} : Gets (fail e : EvalM α) P := by
  intro m b m' e; cases e

theorem Gets.bind {x : EvalM α} {f : α → EvalM β} {P : α → Prop} {P' : β → Prop} (h : Gets x P)
    (next : ∀ a, P a → Gets (f a) P') : Gets (x >>= f) P' := by
  intro m b m' e
  rw [runReadBind] at e
  split at e
  · rename_i a m₁ eq; exact next a (h _ _ _ eq) _ _ _ e
  · cases e

theorem Gets.nested {x : EvalM α} {P : α → Prop} (k : Nat) (h : Gets x P) : Gets (nested k x) P := by
  intro m b m' e
  rw [runReadNested] at e
  split at e
  · cases e
  · rw [runReadBind] at e
    split at e
    · rename_i a m₁ eq; cases e; exact h _ _ _ eq
    · cases e

theorem Gets.any {x : EvalM α} : Gets x fun _ => True := fun _ _ _ _ => trivial

theorem Sim.gets {x : EvalM α} {y : Nat → EvalM β} {P : α → Prop} (sim : Sim t T x y s S Q R) (h : Gets x P) :
    Sim t T x y s S (fun a b s S => Q a b s S ∧ P a) R := by
  intro d
  obtain ⟨K, this⟩ := sim d
  have got := h (s.at t d)
  refine ⟨K, ?_⟩
  generalize x.solo (s.at t d) = p at this got ⊢
  cases this with
  | fuel => exact .fuel
  | stuck h => exact .stuck h
  | ok g q h => exact .ok g ⟨q, got _ _ rfl⟩ h
  | returned g q h => exact .returned g q h
  | hard k h => exact .hard k h

theorem given_gets {x : EvalM Value} {P : Value → Prop} (still : Still x P) (k : given x = some v) :
    P v ∧ Gets x (· = v) := by
  obtain ⟨r, run, -, ok⟩ := still
  unfold given at k
  rw [run] at k
  cases r with
  | error e => cases k
  | ok w =>
    cases k
    refine ⟨ok _ rfl, fun m a m' e => ?_⟩
    rw [run] at e; cases e; rfl

omit [NoCopies q] in
theorem operand_expr {a : Expr} {k : Held × Option Late} (acc : operand q h a = some k) (lit : literal a = some v) :
    ∃ g, expr q h a = some g := by
  match a with
  | .int _ | .bool _ | .unary .. | .binary .. =>
    simp only [operand, Option.map_eq_some_iff] at acc
    obtain ⟨g, acc, -⟩ := acc
    exact ⟨g, acc⟩
  | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
  | .place _ | .call .. | .withDrops .. => simp [literal] at lit

/-- The evaluators of results and of operands give the value of a literal. -/
theorem literal_result {prog : Program} [NoCopies prog] {e : Expr} (lit : literal e = some v) (get : ∀ n st,
    Gets (evalExpr prog n env e st) (· = v)) (n : Nat) :
    (∀ d st, Gets (evalResult prog n env e d st) (· = .value v)) ∧ Gets (evalOperand prog n env e) (· = .val v) := by
  have result : ∀ n d st, Gets (evalResult prog n env e d st) (· = .value v) := by
    intro n d st
    cases n with
    | zero => exact .fail
    | succ n =>
      match e with
      | .int _ | .bool _ | .unary .. | .binary .. =>
        simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
        exact ((get n st).bind fun w e => .pure (by rw [e])).nested 1
      | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
      | .place _ | .call .. | .withDrops .. => simp [literal] at lit
  refine ⟨result n, ?_⟩
  cases n with
  | zero => exact .fail
  | succ n =>
    match e with
    | .int _ | .bool _ | .unary .. | .binary .. =>
      simp only [evalOperand, lateElem, Expr.asTransfer, Interp.lateCall]
      exact ((result n _ _).bind fun w e => .pure (by rw [e]; rfl)).nested 1
    | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
    | .place _ | .call .. | .withDrops .. => simp [literal] at lit

theorem Flat.inverted (f : Flat v) (prog : Program) (call : FunDecl → List Arg → EvalM Result) (destroy : Value → EvalM Unit) :
    invertedResult prog call destroy (.value v) = unary .invert v := by
  cases v <;> first | rfl | (simp [Flat] at f; done)

omit [NoCopies q] in
theorem unary_acc {op : UnOp} {a : Expr} (acc : expr q h (.unary op a) = some h') : (∀ t, op ≠ .cast t) ∧ expr q h a = some h' := by
  cases op <;> simp_all [expr]

omit [NoCopies q] in
/-- The operands and the ends of an operator that the check accepts. -/
theorem binary_acc {op : BinOp} {a b : Expr} (con : (op == .and || op == .or) = false) (acc : expr q h (.binary op a b) = some h') :
    ∃ ga x gb y, operand q h a = some (ga, x) ∧ operand q ga b = some (gb, y) ∧
      constantExpr (.binary op a b) = constantExpr (.binary op (stripExpr a) (stripExpr b)) ∧ loads [x, y] gb = some h' := by
  simp only [expr, con, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
  obtain ⟨⟨ga, x⟩, ka, ⟨gb, y⟩, kb, acc⟩ := acc
  split at acc
  · cases acc
  · rename_i same
    exact ⟨ga, x, gb, y, ka, kb, by simpa [stripExpr] using same, acc⟩

omit [NoCopies q] in
theorem literal_gets (prog : Program) [NoCopies prog] (env : Env) : ∀ {e : Expr} {v : Value} {h h' : Held}, literal e = some v → expr q h e = some h' →
    Flat v ∧ ∀ n st, Gets (evalExpr prog n env e st) (· = v)
  | .int k, v, h, h', lit, acc => by
    cases lit
    refine ⟨flat_intLit, fun n st => ?_⟩
    cases n with
    | zero => exact .fail
    | succ n => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact Gets.nested 1 (.pure rfl)
  | .bool k, v, h, h', lit, acc => by
    cases lit
    refine ⟨flat_bool, fun n st => ?_⟩
    cases n with
    | zero => exact .fail
    | succ n => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact Gets.nested 1 (.pure rfl)
  | .unary op a, v, h, h', lit, acc => by
    obtain ⟨cast, acc⟩ := unary_acc acc
    simp only [literal, Option.bind_eq_some_iff] at lit
    obtain ⟨w, lit, given⟩ := lit
    obtain ⟨flat, get⟩ := literal_gets prog env lit acc
    obtain ⟨flat', get'⟩ := given_gets (still_unary cast flat) given
    refine ⟨flat', fun n st => ?_⟩
    cases n with
    | zero => exact .fail
    | succ n =>
      have tested : Gets (do testedResult op (← evalResult prog n env a) fun v => destroy prog n v) (· = v) := by
        refine ((literal_result lit get n).1 _ _).bind fun r e => ?_
        subst e
        unfold testedResult
        exact get'.bind fun w e => Gets.any.bind fun _ _ => .pure e
      have direct : Gets (do unary op (← evalExpr prog n env a)) (· = v) := (get n _).bind fun w e => by subst e; exact get'
      have inverted : op = .invert → Gets (do
          invertedResult prog (callFun prog n · ·) (destroy prog n) (← evalResult prog n env a)) (· = v) := by
        intro e
        subst e
        refine ((literal_result lit get n).1 _ _).bind fun r e => ?_
        subst e
        rw [flat.inverted]
        exact get'
      cases op with
      | cast t => exact absurd rfl (cast t)
      | neg | pos => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]; exact direct.nested 1
      | invert => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact (inverted rfl).nested 1
      | not | truth =>
        cases a with
        | place _ => simp [literal] at lit
        | _ => simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer, UnOp.isArithmetic]; exact tested.nested 1
  | .binary op a b, v, h, h', lit, acc => by
    simp only [literal] at lit
    split at lit
    · cases lit
    · rename_i con
      obtain ⟨ga, x, gb, y, ka, kb, -, -⟩ := binary_acc (by simpa using con) acc
      simp only [Option.bind_eq_some_iff] at lit
      obtain ⟨v₁, la, v₂, lb, given⟩ := lit
      obtain ⟨_, ea⟩ := operand_expr ka la
      obtain ⟨_, eb⟩ := operand_expr kb lb
      obtain ⟨fa, ga⟩ := literal_gets prog env la ea
      obtain ⟨fb, gb⟩ := literal_gets prog env lb eb
      obtain ⟨flat, get⟩ := given_gets (still_binary op fa fb _) given
      refine ⟨flat, fun n st => ?_⟩
      cases n with
      | zero => exact .fail
      | succ n =>
        have load : ∀ w, Gets (loadOperand prog n env (.val w)) (· = w) := by
          intro w
          cases n with
          | zero => exact .fail
          | succ n => simp only [loadOperand]; exact Gets.nested 1 (.pure rfl)
        have both (lit : Bool) : Gets (do
            let x ← evalOperand prog n env a
            let y ← evalOperand prog n env b
            let (x, y) ← loadPair (loadGetter prog n env) (loadOperand prog n env) lit x y
            binary op x y fun _ => constantExpr (.binary op a b)) (· = v) := by
          refine (literal_result la ga n).2.bind fun _ e => (literal_result lb gb n).2.bind fun _ e' => ?_
          subst e e'
          rw [loadPair_two (x := .val _) (y := .val _) rfl rfl]
          simp only [bind_assoc, pure_bind]
          refine (load _).bind fun _ e => (load _).bind fun _ e' => ?_
          subst e e'
          exact get
        cases op <;> first
          | (exact absurd rfl con)
          | (simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]; exact (both _).nested 1)
  | .num _, _, _, _, lit, _ | .str _, _, _, _, lit, _ | .transfer _, _, _, _, lit, _ | .copy _, _, _, _, lit, _
  | .method .., _, _, _, lit, _ | .list .., _, _, _, lit, _ | .listInit .., _, _, _, lit, _ | .funRef _, _, _, _, lit, _
  | .callValue .., _, _, _, lit, _ | .temp .., _, _, _, lit, _ | .place _, _, _, _, lit, _ | .call .., _, _, _, lit, _
  | .withDrops .., _, _, _, lit, _ => by simp [literal] at lit

/-! # The values of expressions -/

end MojoGrimoire.Soundness.Ended
