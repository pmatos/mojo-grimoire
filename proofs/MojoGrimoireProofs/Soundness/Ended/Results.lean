import MojoGrimoireProofs.Soundness.Ended.Variables
import MojoGrimoireProofs.Check.EnvCases

/-!
What the proof shows of each evaluator of the interpreter (`ExprOk` and the
others), and the evaluator of results from the others.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program}
  {α β γ δ : Type} {c : Nat} {Q : Post α β} {R : RetPost}

/-- What the proof shows of each evaluator, for the budget `n` of the explicit run. -/
def ExprOk (q : Program) (n : Nat) : Prop := ∀ {N : Nat}, 8 * n ≤ N → ∀ {env : Env} {h h' : Held} {e : Expr} {s S : St}
  {t T : Thunk (List Name)} (st st' : Bool), expr q h e = some h' → Good s S → Scope s.store S.store h env →
  Sim t T 0 (evalExpr q n env e st) (evalExpr (stripProgram q) N env (stripExpr e) st') s S (ValQ h h' env s S)

@[inherit_doc ExprOk]
def ResultOk (q : Program) (n : Nat) : Prop := ∀ {N : Nat}, 8 * n ≤ N → ∀ {env : Env} {h h' : Held} {e : Expr} {s S : St}
  {t T : Thunk (List Name)} (d st st' : Bool), expr q h e = some h' → Good s S → Scope s.store S.store h env →
  Sim t T 0 (evalResult q n env e d st) (evalResult (stripProgram q) N env (stripExpr e) d st') s S (RessQ h h' env s S)

@[inherit_doc ExprOk]
def OperandOk (q : Program) (n : Nat) : Prop := ∀ {N : Nat}, 8 * n ≤ N → ∀ {env : Env} {h h' : Held} {e : Expr} {l : Option Late}
  {s S : St} {t T : Thunk (List Name)}, operand q h e = some (h', l) → Good s S → Scope s.store S.store h env →
  Sim t T 0 (evalOperand q n env e) (evalOperand (stripProgram q) N env (stripExpr e)) s S (OpQ l h h' env s S)

@[inherit_doc ExprOk]
def LogicOk (q : Program) (n : Nat) : Prop := ∀ {N : Nat}, 8 * n ≤ N → ∀ {env : Env} {h h' : Held} {op : BinOp} {a b : Expr}
  {pre post : List Place} {s S : St} {t T : Thunk (List Name)}, (op == .and || op == .or) = true →
  logic q h op a b pre post = some h' → Good s S → Scope s.store S.store h env →
  Sim t T 0 (evalLogic q n env (op == .or) a b pre post)
    (evalLogic (stripProgram q) N env (op == .or) (stripExpr a) (stripExpr b) [] []) s S (ValQ h h' env s S)

@[inherit_doc ExprOk]
def CallOk (q : Program) (n : Nat) : Prop := ∀ {N : Nat}, 8 * n ≤ N → ∀ {env : Env} {h h' : Held} {f : Name} {args : List Expr}
  {pre early post : List Place} {s S : St} {t T : Thunk (List Name)} (d : Bool), call q h f args pre (early ++ post) = some h' →
  Good s S → Scope s.store S.store h env →
  Sim t T 0 (evalCall q n env (.call f args) pre early post d)
    (evalCall (stripProgram q) N env (.call f (stripExprs args)) [] [] [] d) s S (RessQ h h' env s S)

/-- Two operands that are read with the places are read in order. -/
theorem loadPair_two {call : GetterCall} {load : Operand → EvalM Value} {lit : Bool} {x y : Operand} (hx : x.rank = 2)
    (hy : y.rank = 2) : loadPair call load lit x y = (do let v ← load x; let w ← load y; Pure.pure (v, w)) := by
  have two : loadFirst Operand.rank load [x, y] (stage := stageWith call) = [x, y].mapM load := by
    unfold loadFirst
    simp [hx, hy]
  cases y <;> first
    | (simp [Operand.rank] at hy; done)
    | (unfold loadPair
       simp only [Bool.and_false, Bool.false_eq_true, ite_false, two, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind])

/-- The explicit run ends values, the other does nothing. -/
theorem Sim.ends {x : EvalM Value} {y : EvalM Value} {ps : List Place} {n k : Nat} {g h' : Held}
    (sim : Sim t T k x y s S (ValQ h g env s S)) (ds : drops ps g = some h') :
    Sim t T k (do let v ← x; dropAll q n env ps; Pure.pure (Result.value v)) y s S (ResQ h h' env s S) := by
  refine sim.thenLeft fun v w s' S' g ⟨e, f, m⟩ => ⟨0, ?_⟩
  refine ((ownDropAll m.scope ds n).weaken (Nat.zero_le _) fun _ _ h => h).and fun _ st fewer => .pure ⟨?_, ?_⟩
  · exact fewer.good g rfl rfl
  · subst e; exact ⟨rfl, f, m.trans fewer.moves⟩

/-- Whether an expression is a call. -/
def isCall : Expr → Bool
  | .call .. => true
  | _ => false

theorem ends_strip {a : Expr} {pre early post : List Place} : stripExpr (.withDrops a pre early post) = stripExpr a := by
  rw [stripExpr]

/-- Read from a variable with ends around it, by the evaluator of results, against the read of the variable. -/
theorem simVarEnds (g : Good s S) (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : expr q h (.withDrops (.place (.var x)) pre early post) = some h') (n : Nat) {N : Nat} (hN : 2 ≤ N) (d st st' : Bool)
    (hc : 2 ≤ c) : Sim t T c (evalResult q n env (.withDrops (.place (.var x)) pre early post) d st)
      (evalExpr (stripProgram q) N env (.place (.var x)) st') s S (ResQ h h' env s S) := by
  obtain ⟨b, v, at1, -⟩ := sc.at1 (ends_read k)
  refine Sim.apart (ownVarEnds sc k at1 n d st) (detVar at1 hN st') (by omega) fun a st ⟨e, f⟩ => ⟨f.good g rfl rfl, e, at1.flat, f.moves⟩

/-- The value of an expression as a result. -/
theorem Sim.asValue {x y : EvalM Value} {k : Nat} (sim : Sim t T k x y s S (ValQ h h' env s S)) :
    Sim t T k (do Pure.pure (Result.value (← x))) y s S (ResQ h h' env s S) := by
  refine sim.thenLeft fun v w s' S' g ⟨e, f, m⟩ => ⟨0, .pure ⟨g, ?_⟩⟩
  subst e; exact ⟨rfl, f, m⟩

/-- What the evaluator of results does with an expression that is no call. -/
theorem resultBody {k : Nat} (E : ExprOk q k) (L : LogicOk q k) {N : Nat} (hN : 8 * k + 4 ≤ N) {e : Expr} (d st st' : Bool)
    (acc : expr q h e = some h') (nc : isCall (stripExpr e) = false) (g : Good s S) (sc : Scope s.store S.store h env) :
    ∃ X, evalResult q (k + 1) env e d st = nested 1 X ∧
      Sim t T 4 X (evalExpr (stripProgram q) N env (stripExpr e) st') s S (ResQ h h' env s S) := by
  have hE : 8 * k ≤ N := by omega
  match e with
  | .int _ | .bool _ | .place _ | .unary .. | .binary .. =>
    refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]; rfl, ?_⟩
    exact ((E hE st st' acc g sc).more (by omega)).asValue
  | .withDrops (.place (.var x)) pre early post =>
    obtain ⟨b, v, at1, -⟩ := sc.at1 (ends_read acc)
    obtain ⟨X, eq, own⟩ := ownVarBody (prog := q) (t := t) sc acc at1 k d st
    refine ⟨X, eq, ?_⟩
    exact Sim.apart own (detVar at1 (by omega) st') (by omega) fun a st ⟨e, f⟩ => ⟨f.good g rfl rfl, e, at1.flat, f.moves⟩
  | .withDrops (.binary op a b) pre early post =>
    by_cases con : (op == .and || op == .or) = true
    · simp only [expr, con, ite_true] at acc
      refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, con, ite_true]; rfl, ?_⟩
      obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [ends_strip, stripExpr]
      have right : evalExpr (stripProgram q) (N + 1) env (.binary op (stripExpr a) (stripExpr b)) st' =
          nested 1 (evalLogic (stripProgram q) N env (op == .or) (stripExpr a) (stripExpr b) [] []) := by
        cases op <;> first | (exact absurd con (by decide)) | simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer] <;> rfl
      rw [right]
      exact (((L (by omega) con acc g sc).more (by omega)).rightNested 1 (c := 3)).asValue
    · have con' : (op == .and || op == .or) = false := by simpa using con
      have acc' : (expr q h (.binary op a b) >>= drops (pre ++ early ++ post)) = some h' := by
        simp only [expr, con', Bool.false_eq_true, ite_false] at acc ⊢
        rw [← acc]
        simp only [Option.bind_eq_bind, Option.bind_assoc]
        congr 1; funext x; congr 1; funext y
        split <;> rfl
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc'
      obtain ⟨g', acc, ds⟩ := acc'
      refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, con]; rfl, ?_⟩
      rw [ends_strip]
      exact ((E hE st st' acc g sc).more (by omega)).ends ds
  | .withDrops (.withDrops (.place (.var x)) a b c) pre early post =>
    simp only [expr.eq_def q h (.withDrops (.withDrops (.place (.var x)) a b c) pre early post), Option.bind_eq_bind,
      Option.bind_eq_some_iff] at acc
    obtain ⟨g', acc, ds⟩ := acc
    have outer : explicitBuiltinCopy q env (.withDrops (.withDrops (.place (.var x)) a b c) pre early post) =
      .withDrops (.withDrops (.place (.var x)) a b c) pre early post := rfl
    refine ⟨_, by simp only [evalResult, outer, ends_transfer (expr_ends acc).1]; rfl, ?_⟩
    rw [ends_strip]
    exact ((E hE st st' acc g sc).more (by omega)).ends ds
  | .withDrops (.int _) pre early post | .withDrops (.bool _) pre early post | .withDrops (.unary ..) pre early post =>
    simp only [expr, Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨g', acc, ds⟩ := acc
    refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?]; rfl, ?_⟩
    rw [ends_strip]
    exact ((E hE st st' (by simpa only [expr] using acc) g sc).more (by omega)).ends ds
  | .call f args => simp [stripExpr, isCall] at nc
  | .withDrops (.call f args) .. => simp [stripExpr, isCall] at nc
  | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp .. =>
    simp [expr] at acc
  | .withDrops (.num _) .. | .withDrops (.str _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.funRef _) ..
  | .withDrops (.callValue ..) .. | .withDrops (.temp ..) .. | .withDrops (.place (.field ..)) .. | .withDrops (.place (.index ..)) ..
  | .withDrops (.place (.transferred ..)) .. | .withDrops (.place (.deref ..)) .. => simp [expr] at acc
  | .withDrops (.withDrops (.int _) ..) .. | .withDrops (.withDrops (.bool _) ..) .. | .withDrops (.withDrops (.unary ..) ..) ..
  | .withDrops (.withDrops (.binary ..) ..) .. | .withDrops (.withDrops (.call ..) ..) .. | .withDrops (.withDrops (.withDrops ..) ..) ..
  | .withDrops (.withDrops (.num _) ..) .. | .withDrops (.withDrops (.str _) ..) .. | .withDrops (.withDrops (.transfer _) ..) ..
  | .withDrops (.withDrops (.copy _) ..) .. | .withDrops (.withDrops (.method ..) ..) .. | .withDrops (.withDrops (.list ..) ..) ..
  | .withDrops (.withDrops (.listInit ..) ..) .. | .withDrops (.withDrops (.funRef _) ..) .. | .withDrops (.withDrops (.callValue ..) ..) ..
  | .withDrops (.withDrops (.temp ..) ..) .. | .withDrops (.withDrops (.place (.field ..)) ..) .. | .withDrops
    (.withDrops (.place (.index ..)) ..) ..
  | .withDrops (.withDrops (.place (.transferred ..)) ..) .. | .withDrops (.withDrops (.place (.deref ..)) ..) .. => simp [expr] at acc

/-- The expressions that the check knows, without their ends. -/
inductive Bare : Expr → Prop
  | int (k : Int) : Bare (.int k)
  | bool (b : Bool) : Bare (.bool b)
  | var (x : Name) : Bare (.place (.var x))
  | unary {op : UnOp} {a : Expr} : (∀ t, op ≠ .cast t) → Bare (.unary op a)
  | binary {op : BinOp} {a b : Expr} : Bare (.binary op a b)
  | call {f : Name} {args : List Expr} : Bare (.call f args)

theorem bare {e : Expr} (acc : expr q h e = some h') : Bare (stripExpr e) := by
  have cast : ∀ {op : UnOp} {a : Expr} {h h' : Held}, expr q h (.unary op a) = some h' → ∀ t, op ≠ .cast t := by
    intro op a h h' acc t e
    subst e
    simp [expr] at acc
  match e with
  | .int _ | .bool _ | .place (.var _) | .binary .. | .call .. => rw [stripExpr]; try rw [stripPlace]
                                                                  constructor
  | .unary .. => rw [stripExpr]; exact .unary (cast acc)
  | .withDrops (.place (.var _)) .. | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops
    (.binary ..) .. | .withDrops (.call ..) .. =>
    rw [stripExpr, stripExpr]; try rw [stripPlace]
    constructor
  | .withDrops (.unary ..) .. =>
    simp only [expr.eq_def q h (.withDrops (.unary ..) ..), Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨_, acc, -⟩ := acc
    rw [stripExpr, stripExpr]; exact .unary (cast acc)
  | .withDrops (.withDrops (.place (.var _)) ..) .. => rw [stripExpr, stripExpr, stripExpr, stripPlace]; constructor
  | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
  | .place (.field ..) | .place (.index ..) | .place (.transferred ..) | .place (.deref ..) => simp [expr] at acc
  | .withDrops (.num _) .. | .withDrops (.str _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.funRef _) ..
  | .withDrops (.callValue ..) .. | .withDrops (.temp ..) .. | .withDrops (.place (.field ..)) .. | .withDrops (.place (.index ..)) ..
  | .withDrops (.place (.transferred ..)) .. | .withDrops (.place (.deref ..)) .. => simp [expr] at acc
  | .withDrops (.withDrops (.int _) ..) .. | .withDrops (.withDrops (.bool _) ..) .. | .withDrops (.withDrops (.unary ..) ..) ..
  | .withDrops (.withDrops (.binary ..) ..) .. | .withDrops (.withDrops (.call ..) ..) .. | .withDrops (.withDrops (.withDrops ..) ..) ..
  | .withDrops (.withDrops (.num _) ..) .. | .withDrops (.withDrops (.str _) ..) .. | .withDrops (.withDrops (.transfer _) ..) ..
  | .withDrops (.withDrops (.copy _) ..) .. | .withDrops (.withDrops (.method ..) ..) .. | .withDrops (.withDrops (.list ..) ..) ..
  | .withDrops (.withDrops (.listInit ..) ..) .. | .withDrops (.withDrops (.funRef _) ..) .. | .withDrops (.withDrops (.callValue ..) ..) ..
  | .withDrops (.withDrops (.temp ..) ..) .. | .withDrops (.withDrops (.place (.field ..)) ..) .. | .withDrops
    (.withDrops (.place (.index ..)) ..) ..
  | .withDrops (.withDrops (.place (.transferred ..)) ..) .. | .withDrops (.withDrops (.place (.deref ..)) ..) .. => simp [expr] at acc

/-- An expression that is a call without its ends. -/
theorem call_shape {e : Expr} (acc : expr q h e = some h') (is : isCall (stripExpr e) = true) :
    ∃ f args, stripExpr e = .call f (stripExprs args) ∧ ((e = .call f args ∧ call q h f args [] [] = some h') ∨
      ∃ pre early post, e = .withDrops (.call f args) pre early post ∧ call q h f args pre (early ++ post) = some h') := by
  match e with
  | .call f args => exact ⟨f, args, by rw [stripExpr], .inl ⟨rfl, by simpa only [expr] using acc⟩⟩
  | .withDrops (.call f args) pre early post =>
    exact ⟨f, args, by rw [stripExpr, stripExpr], .inr ⟨pre, early, post, rfl, by simpa only [expr] using acc⟩⟩
  | .withDrops (.withDrops (.call ..) ..) .. => simp [expr] at acc
  | .withDrops (.withDrops (.withDrops ..) ..) .. => simp [expr] at acc
  | .withDrops (.temp ..) .. | .temp .. | .withDrops (.withDrops (.temp ..) ..) .. => simp [expr] at acc
  | .int _ | .bool _ | .place _ | .binary .. | .unary .. | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit ..
  | .funRef _ | .callValue .. => simp [stripExpr, isCall] at is
  | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops (.place _) .. | .withDrops (.binary ..) .. | .withDrops (.unary ..) ..
  | .withDrops (.num _) .. | .withDrops (.str _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.funRef _) ..
  | .withDrops (.callValue ..) .. => simp [stripExpr, isCall] at is
  | .withDrops (.withDrops (.int _) ..) .. | .withDrops (.withDrops (.bool _) ..) .. | .withDrops (.withDrops (.unary ..) ..) ..
  | .withDrops (.withDrops (.binary ..) ..) .. | .withDrops (.withDrops (.place _) ..) ..
  | .withDrops (.withDrops (.num _) ..) .. | .withDrops (.withDrops (.str _) ..) .. | .withDrops (.withDrops (.transfer _) ..) ..
  | .withDrops (.withDrops (.copy _) ..) .. | .withDrops (.withDrops (.method ..) ..) .. | .withDrops (.withDrops (.list ..) ..) ..
  | .withDrops (.withDrops (.listInit ..) ..) .. | .withDrops (.withDrops (.funRef _) ..) .. | .withDrops (.withDrops
    (.callValue ..) ..) .. =>
    simp [stripExpr, isCall] at is

/-- The results of an expression, from those below. -/
theorem resultStep {n : Nat} (E : ExprOk q n) (L : LogicOk q n) (C : CallOk q n) : ResultOk q (n + 1) := by
  intro N hN env h h' e s S t T d st st' acc g sc
  obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  by_cases nc : isCall (stripExpr e) = false
  · obtain ⟨X, eq, body⟩ := resultBody E L (N := N) (by omega) d st st' acc nc g sc (t := t) (T := T)
    have right : evalResult (stripProgram q) (N + 1) env (stripExpr e) d st' =
        nested 1 (do Pure.pure (Result.value (← evalExpr (stripProgram q) N env (stripExpr e) st'))) := by
      have b := bare acc
      generalize stripExpr e = e' at b nc ⊢
      cases b with
      | call => cases nc
      | _ => simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
    rw [eq, right]
    refine .leftNested 1 ((Sim.rightNested 1 (c := 7) ?_))
    have : Sim t T 7 (X >>= Pure.pure) _ s S _ := (body.more (by omega)).bind (Q' := RessQ h h' env s S) fun r w s' S' g ⟨e, f, m⟩ =>
      .pure g ⟨w, e, rfl, f, m⟩
    simpa using this
  · obtain ⟨f, args, strip, way⟩ := call_shape acc (by simpa using nc)
    rw [strip]
    have right : evalResult (stripProgram q) (N + 1) env (.call f (stripExprs args)) d st' =
        nested 1 (evalCall (stripProgram q) N env (.call f (stripExprs args)) [] [] [] d) := by
      simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
    rw [right]
    rcases way with ⟨rfl, k⟩ | ⟨pre, early, post, rfl, k⟩
    · simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
      exact (C (early := []) (by omega) d k g sc).nested 1 1 (by omega)
    · simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?]
      exact (C (by omega) d k g sc).nested 1 1 (by omega)

end MojoGrimoire.Soundness.Ended
