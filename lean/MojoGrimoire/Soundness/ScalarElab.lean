import MojoGrimoire.Soundness.ScalarProgram

/-!
Elaboration preserves a scalar function, and so a program of them, whose
locals require no destruction: its `Int` and `Bool` parameters own no
slot that a drop destroys. Scalar expressions make no calls with
temporary origins: a call runs a function that returns a value, never a
reference, and reads no getter late, and its scalar arguments elaborate to
themselves. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either. A `return` keeps its value: it moves a variable out
or computes an operation that keeps no owned slot alive. Both passes
preserve branches and loop bodies. A hidden temporary, recognizable by its reserved name, can own a slot
even at scalar type. The final theorem states the slot condition explicitly.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- Naming temporary origins preserves a scalar expression and the set of temporaries. -/
theorem tempExpr_scalar (prog : Program) (fragment : ScalarFunctions prog) (env : TyEnv) (acc : Temps)
    (e : Expr) (free : callsFree prog e = true) (h : scalarExpr e = true) :
    tempExpr prog env acc e = (e, acc) := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args =>
    have ha := scalarCall_args h
    obtain ⟨hf, hfa⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFree] using free)
    have ht := tempArgs_scalar prog fragment env acc args hfa ha
    cases hc : MojoGrimoire.Check.callSig prog f with
    | error => simp [tempExpr, refCallee, hc, Except.toOption, ht]
    | ok sig =>
      obtain ⟨fd, callee, rfl⟩ := fragment.signature hf hc
      simp [tempExpr, refCallee, hc, Except.toOption, MojoGrimoire.Check.funSig, callee.origin, ht]
  | .unary op a =>
    simp [tempExpr, tempExpr_scalar prog fragment env acc a (by simpa only [callsFree] using free) h]
  | .binary op a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fa, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFree] using free)
    simp [tempExpr, tempExpr_scalar prog fragment env acc a fa ha,
      tempExpr_scalar prog fragment env acc b fb hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- Naming temporaries in scalar arguments, with no temporary origin
parameter, preserves the arguments in order. -/
theorem tempArgs_scalar (prog : Program) (fragment : ScalarFunctions prog) (env : TyEnv) (acc : Temps)
    (args : List Expr) (free : callsFreeArgs prog args = true) (h : scalarArgs args = true) :
    tempArgs prog env [] acc args = (args, acc) := by
  match args with
  | [] => rfl
  | a :: rest =>
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fa, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFreeArgs] using free)
    simp [tempArgs, tempExpr_scalar prog fragment env acc a fa ha, wrapTemp,
      tempArgs_scalar prog fragment env acc rest fr hr]
termination_by structural args
end

/-- The only expression statement of the scalar grammar calls a function
with scalar arguments. -/
theorem scalarStmt_expr {e : Expr} (h : scalarStmt (.expr e) = true) :
    ∃ f args, e = .call f args ∧ scalarExpr (.call f args) = true := by
  cases e with
  | call f args => exact ⟨f, args, rfl, h⟩
  | _ => simp [scalarStmt] at h

mutual
/-- The temporary pass preserves a scalar statement and introduces no declarations. -/
theorem tempStmt_scalar (prog : Program) (fragment : ScalarFunctions prog) (env : TyEnv) (k : Nat)
    (s : Stmt) (free : stmtFree prog s = true) (h : scalarStmt s = true) :
    tempStmt prog env k s = ([s], k) := by
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    have he : scalarExpr e = true := (Bool.and_eq_true_iff.mp h).2
    have fe : callsFree prog e = true := by simpa [stmtFree] using free
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e fe he, withTemps, tempDecls]
  | .assign (.var x) e =>
    simp [tempStmt, tempPlace, tempExpr_scalar prog fragment env (k, []) e free h, withTemps, tempDecls]
  | .print args =>
    simp [tempStmt, tempArgs_scalar prog fragment env (k, []) args
      ((callsFreeArgs_eq_all prog args).trans free) ((scalarArgs_eq_all args).trans h),
      withTemps, tempDecls]
  | .ifElse c yes no =>
    obtain ⟨hcy, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hy⟩ := Bool.and_eq_true_iff.mp hcy
    obtain ⟨fcy, fn⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    obtain ⟨fc, fy⟩ := Bool.and_eq_true_iff.mp fcy
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c fc hc,
      tempBlock_scalar prog fragment env k yes fy hy,
      tempBlock_scalar prog fragment env k no fn hn, tempDecls]
  | .whileLoop c body =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fc, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c fc hc,
      tempBlock_scalar prog fragment env k body fb hb,
      tempDecls]
  | .expr e =>
    obtain ⟨f, args, rfl, ha⟩ := scalarStmt_expr h
    have ht : tempExpr prog env (k, []) (.call f args) = (.call f args, (k, [])) :=
      tempExpr_scalar prog fragment env (k, []) (.call f args) free ha
    simp [tempStmt, ht, withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e free h, withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => contradiction
termination_by structural s

/-- Every block of scalar code passes through temporary naming unchanged. -/
theorem tempBlock_scalar (prog : Program) (fragment : ScalarFunctions prog) (env : TyEnv) (k : Nat)
    (body : List Stmt) (free : blockFree prog body = true) (h : scalarBlock body = true) :
    tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fs, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [blockFree] using free)
    simp [tempBlock, tempStmt_scalar prog fragment env k s fs hs,
      tempBlock_scalar prog fragment _ k rest fr hr]
termination_by structural body
end

/-- A scalar expression whose calls run no code of a struct reads no
getter late. -/
theorem scalar_not_late {prog : Program} (e : Expr) (free : callsFree prog e = true)
    (h : scalarExpr e = true) : lateValue prog e = false ∧ isGetter prog e = false := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | contradiction | skip
  simp [lateValue, isGetter, lateGetter_free (callsFree_call free).1]

/-- Assigning a scalar expression whose calls run no code of a struct to a
variable, in a program of scalar functions, adds no destruction for a
call's result: such a call returns a value that needs none. -/
theorem throughRef_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (x : Name) (e : Expr)
    (free : callsFree ctx.prog e = true) (h : scalarExpr e = true) : throughRef ctx (.var x) e e = e := by
  cases hr : refCallee ctx.prog ctx.env e with
  | none => simp only [throughRef, hr]; cases ctx.sl.aliases.lookup x <;> rfl
  | some pr =>
    obtain ⟨sig, args⟩ := pr
    have drop : needsDrop sig.result = false := by
      cases e with
      | call f as =>
        simp only [refCallee, Option.map_eq_some_iff, Prod.mk.injEq] at hr
        obtain ⟨sig', ok, rfl, -⟩ := hr
        cases hc : MojoGrimoire.Check.callSig ctx.prog f with
        | error => simp [hc, Except.toOption] at ok
        | ok sig'' =>
          simp only [hc, Except.toOption, Option.some.injEq] at ok
          subst ok
          obtain ⟨fd, callee, rfl⟩ := fragment.signature (callsFree_call free).1 hc
          rcases fragment.result callee.mem with v | v | v <;>
            simp [MojoGrimoire.Check.funSig, v, needsDrop]
      | _ => first | contradiction | simp [refCallee] at hr
    simp only [throughRef, hr]
    cases ctx.sl.aliases.lookup x <;> simp [drop]

/-- Without owned slots, an operation destroys nothing before or after it runs. -/
theorem opDrops_no_owned (d : List (List Place × Bool)) (after : List Place) :
    (opDrops [] d after).1 = [] ∧ (opDrops [] d after).2.1 = [] := by
  simp [opDrops]

/-- An operation with no scheduled destruction keeps its elaborated syntax. -/
theorem out_no_drops (ctx : Ctx) (top : Bool) (src e : Expr)
    (u inner moved : List Place) :
    (Elaborated.opAt ctx top src e u [] [] inner moved).out = e := by
  cases top <;> rfl

mutual
/-- With no owned slots to destroy, elaborating a scalar expression keeps
its syntax for every continuation and at any nesting depth. -/
theorem elabExpr_scalar (ctx : Ctx) (owned : ctx.owned = [])
    (top : Bool) (e : Expr) (after : List Place) (free : callsFree ctx.prog e = true)
    (h : scalarExpr e = true) : (elabExpr ctx top e after).out = e := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args =>
    have ha := scalarCall_args h
    have fa := (Bool.and_eq_true_iff.mp (by simpa only [callsFree] using free)).2
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
      elabOps_scalar ctx owned args _ [] fa ha]
  | .unary op a =>
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      out_no_drops, elabExpr_scalar ctx owned false a _ (by simpa only [callsFree] using free) h]
  | .binary op a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fa, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFree] using free)
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      (scalar_not_late a fa ha).1, (scalar_not_late b fb hb).1,
      (scalar_not_late a fa ha).2, Bool.false_eq_true, ite_false]
    split <;> simp [diff, Elaborated.op, withDropsOf, out_no_drops,
      elabExpr_scalar ctx owned false a _ fa ha, elabExpr_scalar ctx owned false b _ fb hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- With no owned slots to destroy, elaborating scalar operands keeps
them in order. -/
theorem elabOps_scalar (ctx : Ctx) (owned : ctx.owned = [])
    (es : List Expr) (after held : List Place) (free : callsFreeArgs ctx.prog es = true)
    (h : scalarArgs es = true) : (elabOps ctx es after held).out = es := by
  match es with
  | [] => rfl
  | e :: rest =>
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fe, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [callsFreeArgs] using free)
    simp only [elabOps, (scalar_not_late e fe he).1, (scalar_not_late e fe he).2,
      Bool.false_eq_true, ite_false, elabExpr_scalar ctx owned false e _ fe he,
      elabOps_scalar ctx owned rest after held fr hr]
termination_by structural es
end

/-- Elaborating scalar print operands keeps their order and syntax when no slots are owned. -/
theorem printOps_scalar (ctx : Ctx) (owned : ctx.owned = [])
    (args : List Expr) (after : List Place) (es : List Expr)
    (free : es.all (callsFree ctx.prog) = true) (h : es.all scalarExpr = true) :
    elabPrintOps ctx args after es = es := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fa, fr⟩ := Bool.and_eq_true_iff.mp free
    simp [elabPrintOps, (scalar_not_late a fa ha).2, ih fr hr,
      elabExpr_scalar ctx owned false a _ fa ha]

/-- Assignment with no owned slots has no destruction to schedule before the store. -/
theorem split_no_owned (ctx : Ctx) (owned : ctx.owned = []) (p : Place) (e out : Expr) :
    storeSplit ctx p e out [] = none ∨ storeSplit ctx p e out [] = some [] := by
  suffices h : (storeSplit ctx p e out []).getD [] = [] by
    cases hs : storeSplit ctx p e out [] <;> simp_all
  unfold storeSplit
  simp only [owned, List.contains_nil, Bool.false_eq_true, ite_false, List.filter_nil]
  repeat' split
  all_goals rfl

/-- A scalar assignment elaborates to the same store when the context owns no slots. -/
theorem assign_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (owned : ctx.owned = [])
    (x : Name) (e : Expr) (after : List Place) (free : callsFree ctx.prog e = true)
    (he : scalarExpr e = true) : elabAssign ctx (.var x) e after = [.assign (.var x) e] := by
  have href := throughRef_scalar ctx fragment x e free he
  obtain hs | hs := split_no_owned ctx owned (.var x) e e <;>
    simp [elabAssign, owned, elabPlace, elabExpr_scalar ctx owned true e _ free he, href, hs,
      diff, beforeStore, drops]

/-- The value of a scalar `return` elaborates to itself when no slots are owned. -/
theorem elabReturn_scalar (ctx : Ctx) (owned : ctx.owned = [])
    (e : Expr) (free : callsFree ctx.prog e = true) (h : scalarExpr e = true) : elabReturn ctx e = e := by
  match e with
  | .place (.var _) => rfl
  | .int _ | .bool _ | .call .. | .unary .. | .binary .. =>
    simp [elabReturn, opKeep, directOf, locOperand, owned, diff, (scalar_not_late _ free h).2,
      (scalar_not_late _ free h).1, elabExpr_scalar ctx owned false _ _ free h]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction

mutual
/-- In a program of scalar functions, elaboration preserves a scalar
statement whose calls run no code of a struct in a context with no owned
slots. -/
theorem elabStmt_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (owned : ctx.owned = [])
    (s : Stmt) (after : List Place) (free : stmtFree ctx.prog s = true) (h : scalarStmt s = true) :
    elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, owned, drops]
  | .decl x t (some e) =>
    have he : scalarExpr e = true := (Bool.and_eq_true_iff.mp h).2
    have fe : callsFree ctx.prog e = true := by simpa [stmtFree] using free
    simp [elabStmt, elabExpr_scalar ctx owned true e _ fe he, owned, drops]
  | .assign (.var x) e => exact assign_scalar ctx fragment owned x e after free h
  | .print args =>
    simp [elabStmt, elabPrintArgs, printOps_scalar ctx owned args _ args free h, owned, drops]
  | .ifElse c yes no =>
    obtain ⟨hcy, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hy⟩ := Bool.and_eq_true_iff.mp hcy
    obtain ⟨fcy, fn⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    obtain ⟨fc, fy⟩ := Bool.and_eq_true_iff.mp fcy
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned true c _ fc hc,
      elabBlock_scalar ctx fragment owned yes after fy hy,
      elabBlock_scalar ctx fragment owned no after fn hn]
  | .whileLoop c body =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fc, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned false c _ fc hc,
      elabBlock_scalar ctx fragment owned body _ fb hb]
  | .expr e =>
    obtain ⟨f, args, rfl, ha⟩ := scalarStmt_expr h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned true (.call f args) _ free ha]
  | .ret none => simp [elabStmt]
  | .ret (some e) => simp [elabStmt, elabReturn_scalar ctx owned e free h]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => contradiction
termination_by structural s

/-- In a program of scalar functions, elaboration keeps the syntax of every
scalar statement whose calls run no code of a struct in a block with no
owned slots, even as the declarations change the environment of the
suffix. -/
theorem elabBlock_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (owned : ctx.owned = [])
    (body : List Stmt) (after : List Place) (free : blockFree ctx.prog body = true)
    (h : scalarBlock body = true) : (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fs, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [blockFree] using free)
    simp [elabBlockLive, elabStmt_scalar ctx fragment owned s _ fs hs]
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    exact elabBlock_scalar { ctx with sl, env } fragment owned rest after fr hr
termination_by structural body
end

/-- Scalar parameters own no slot that a drop destroys. -/
theorem ownedParams_scalar {params : List Param} (scalar : ∀ prm ∈ params, scalarParam prm = true) :
    ownedParams params = [] := by
  simp only [ownedParams, paramSlots, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  rcases (scalarParam_parts (scalar prm mem)).2 with t | t <;> simp [t, needsDrop]

/-- In a program of scalar functions, a function with scalar parameters and
a scalar body whose calls run no code of a struct, with no
destructor-owned slots, elaborates to itself, whatever its name, result
and origin. Scalar locals parsed from source satisfy the slot condition;
names beginning with a percent sign are reserved for the elaborator's
hidden temporaries. -/
theorem elabFun_scalar (prog : Program) (fragment : ScalarFunctions prog) (fd : FunDecl)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true) (free : blockFree prog fd.body = true)
    (h : scalarBlock fd.body = true) (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  have owned := ownedParams_scalar params
  obtain ⟨name, ps, result, body, origin⟩ := fd
  simp only at params h slots owned free
  simp [elabFun, tempBlock_scalar prog fragment _ 0 body free h, elabBody, owned, slots,
    MojoGrimoire.Check.union, drops]
  exact elabBlock_scalar _ fragment rfl body _ free h

/-- A program of scalar functions with no destructor-owned locals is itself
the result of elaboration: its functions elaborate to themselves, and the
fragment leaves its structs as they are. The program's declaration order
is preserved for every representation of that order. -/
theorem elabProgram_scalar (prog : Program) (h : ScalarFunctions prog)
    (slots : ∀ fd ∈ prog.funs, declaredBlock fd.body = []) : elabProgram prog = prog := by
  obtain ⟨structs, funs⟩ := id h
  have same : prog.funs.map (elabFun prog) = prog.funs := by
    conv => rhs; rw [← List.map_id prog.funs]
    apply List.map_congr_left
    intro fd mem
    obtain ⟨params, -, body⟩ := scalarFun_parts (funs fd mem).1
    exact elabFun_scalar prog h fd params (funs fd mem).2 body (slots fd mem)
  have sameStructs : prog.structs.map (elabStruct prog) = prog.structs := by
    conv => rhs; rw [← List.map_id prog.structs]
    exact List.map_congr_left fun sd mem => (structs sd mem).2
  cases prog with
  | mk ss fs order =>
    simp only at same sameStructs
    simp [elabProgram, same, sameStructs]

end MojoGrimoire.Soundness
