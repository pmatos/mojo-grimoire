import MojoGrimoire.Soundness.ScalarProgram

/-!
Elaboration preserves a parameterless scalar function, and so a program of
them, whose locals require no destruction.
Scalar expressions make no calls with temporary origins: a call with no
arguments runs a function that returns a value, never a reference, and
reads no getter late. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either. A `return` keeps its value: it moves a variable out
or computes an operation that keeps no owned slot alive. Both passes
preserve branches and loop bodies. A hidden temporary, recognizable by its reserved name, can own a slot
even at scalar type. The final theorem states the slot condition explicitly.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporary origins preserves a scalar expression and the set of temporaries. -/
theorem tempExpr_scalar (prog : Program) (env : TyEnv) (acc : Temps) (e : Expr)
    (h : scalarExpr e = true) : tempExpr prog env acc e = (e, acc) := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call _ [] => simp [tempExpr, tempArgs]
  | .unary op a =>
    simp [tempExpr, tempExpr_scalar prog env acc a h]
  | .binary op a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tempExpr, tempExpr_scalar prog env acc a ha, tempExpr_scalar prog env acc b hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .call _ (_ :: _) | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- Naming temporaries in scalar print arguments preserves the arguments in order. -/
theorem tempArgs_scalar (prog : Program) (env : TyEnv) (acc : Temps) (args : List Expr)
    (h : args.all scalarExpr = true) : tempArgs prog env [] acc args = (args, acc) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempArgs, tempExpr_scalar prog env acc a ha, wrapTemp, ih hr]

/-- The only expression statement of the scalar grammar calls a function
with no arguments. -/
theorem scalarStmt_expr {e : Expr} (h : scalarStmt (.expr e) = true) : ∃ f, e = .call f [] := by
  cases e with
  | call f args =>
    cases args with
    | nil => exact ⟨f, rfl⟩
    | cons => simp [scalarStmt] at h
  | _ => simp [scalarStmt] at h

mutual
/-- The temporary pass preserves a scalar statement and introduces no declarations. -/
theorem tempStmt_scalar (prog : Program) (env : TyEnv) (k : Nat) (s : Stmt)
    (h : scalarStmt s = true) : tempStmt prog env k s = ([s], k) := by
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    have he : scalarExpr e = true := (Bool.and_eq_true_iff.mp h).2
    simp [tempStmt, tempExpr_scalar prog env (k, []) e he, withTemps, tempDecls]
  | .assign (.var x) e =>
    simp [tempStmt, tempPlace, tempExpr_scalar prog env (k, []) e h, withTemps, tempDecls]
  | .print args =>
    simp [tempStmt, tempArgs_scalar prog env (k, []) args h, withTemps, tempDecls]
  | .ifElse c yes no =>
    obtain ⟨hcy, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hy⟩ := Bool.and_eq_true_iff.mp hcy
    simp [tempStmt, tempExpr_scalar prog env (k, []) c hc, tempBlock_scalar prog env k yes hy,
      tempBlock_scalar prog env k no hn, tempDecls]
  | .whileLoop c body =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tempStmt, tempExpr_scalar prog env (k, []) c hc, tempBlock_scalar prog env k body hb,
      tempDecls]
  | .expr e =>
    obtain ⟨f, rfl⟩ := scalarStmt_expr h
    simp [tempStmt, tempExpr, tempArgs, withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp [tempStmt, tempExpr_scalar prog env (k, []) e h, withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => contradiction
termination_by structural s

/-- Every block of scalar code passes through temporary naming unchanged. -/
theorem tempBlock_scalar (prog : Program) (env : TyEnv) (k : Nat) (body : List Stmt)
    (h : scalarBlock body = true) : tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempBlock, tempStmt_scalar prog env k s hs, tempBlock_scalar prog _ k rest hr]
termination_by structural body
end

/-- A scalar expression in a program with no structs reads no getter late. -/
theorem scalar_not_late {prog : Program} (noStructs : prog.structs = []) (e : Expr)
    (h : scalarExpr e = true) : lateValue prog e = false ∧ isGetter prog e = false := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | contradiction | skip
  simp [lateValue, isGetter, MojoGrimoire.Soundness.lateGetter_nil noStructs]

/-- Assigning a scalar expression to a variable, in a program of scalar
functions, adds no destruction for a call's result: a call returns a
value that needs none. -/
theorem throughRef_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (x : Name) (e : Expr)
    (h : scalarExpr e = true) : throughRef ctx (.var x) e e = e := by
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
          obtain ⟨fd, found, -, -, -, result⟩ := fragment.signature hc
          rcases fragment.result (MojoGrimoire.Soundness.findCallee_mem fragment.1 found) with
            v | v | v <;> simp [result, v, needsDrop]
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

/-- With no owned slots to destroy, elaborating a scalar expression keeps
its syntax for every continuation and at any nesting depth. -/
theorem elabExpr_scalar (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (top : Bool) (e : Expr) (after : List Place) (h : scalarExpr e = true) :
    (elabExpr ctx top e after).out = e := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call _ [] =>
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops]
    simp [elabOps]
  | .unary op a =>
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      out_no_drops, elabExpr_scalar ctx noStructs owned false a _ h]
  | .binary op a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      (scalar_not_late noStructs a ha).1, (scalar_not_late noStructs b hb).1,
      (scalar_not_late noStructs a ha).2, Bool.false_eq_true, ite_false]
    split <;> simp [diff, Elaborated.op, withDropsOf, out_no_drops,
      elabExpr_scalar ctx noStructs owned false a _ ha, elabExpr_scalar ctx noStructs owned false b _ hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .call _ (_ :: _) | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- Elaborating scalar print operands keeps their order and syntax when no slots are owned. -/
theorem printOps_scalar (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (args : List Expr)
    (after : List Place) (es : List Expr) (h : es.all scalarExpr = true) :
    elabPrintOps ctx args after es = es := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [elabPrintOps, (scalar_not_late noStructs a ha).2, ih hr,
      elabExpr_scalar ctx noStructs owned false a _ ha]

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
    (x : Name) (e : Expr) (after : List Place) (he : scalarExpr e = true) :
    elabAssign ctx (.var x) e after = [.assign (.var x) e] := by
  have href := throughRef_scalar ctx fragment x e he
  obtain hs | hs := split_no_owned ctx owned (.var x) e e <;>
    simp [elabAssign, owned, elabPlace, elabExpr_scalar ctx fragment.1 owned true e _ he, href, hs,
      diff, beforeStore, drops]

/-- The value of a scalar `return` elaborates to itself when no slots are owned. -/
theorem elabReturn_scalar (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (e : Expr) (h : scalarExpr e = true) : elabReturn ctx e = e := by
  match e with
  | .place (.var _) => rfl
  | .int _ | .bool _ | .call _ [] | .unary .. | .binary .. =>
    simp [elabReturn, opKeep, directOf, locOperand, owned, diff, (scalar_not_late noStructs _ h).2,
      (scalar_not_late noStructs _ h).1, elabExpr_scalar ctx noStructs owned false _ _ h]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .call _ (_ :: _) | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction

mutual
/-- In a program of scalar functions, elaboration preserves a scalar
statement in a context with no owned slots. -/
theorem elabStmt_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (owned : ctx.owned = [])
    (s : Stmt) (after : List Place) (h : scalarStmt s = true) : elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, owned, drops]
  | .decl x t (some e) =>
    have he : scalarExpr e = true := (Bool.and_eq_true_iff.mp h).2
    simp [elabStmt, elabExpr_scalar ctx fragment.1 owned true e _ he, owned, drops]
  | .assign (.var x) e => exact assign_scalar ctx fragment owned x e after h
  | .print args =>
    simp [elabStmt, elabPrintArgs, printOps_scalar ctx fragment.1 owned args _ args h, owned, drops]
  | .ifElse c yes no =>
    obtain ⟨hcy, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hy⟩ := Bool.and_eq_true_iff.mp hcy
    simp [elabStmt, owned, drops, elabExpr_scalar ctx fragment.1 owned true c _ hc,
      elabBlock_scalar ctx fragment owned yes after hy, elabBlock_scalar ctx fragment owned no after hn]
  | .whileLoop c body =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx fragment.1 owned false c _ hc,
      elabBlock_scalar ctx fragment owned body _ hb]
  | .expr e =>
    obtain ⟨f, rfl⟩ := scalarStmt_expr h
    simp [elabStmt, elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      out_no_drops, elabOps, drops]
  | .ret none => simp [elabStmt]
  | .ret (some e) => simp [elabStmt, elabReturn_scalar ctx fragment.1 owned e h]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => contradiction
termination_by structural s

/-- In a program of scalar functions, elaboration keeps the syntax of every
scalar statement in a block with no owned slots, even as the declarations change the environment of the suffix. -/
theorem elabBlock_scalar (ctx : Ctx) (fragment : ScalarFunctions ctx.prog) (owned : ctx.owned = [])
    (body : List Stmt) (after : List Place) (h : scalarBlock body = true) :
    (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [elabBlockLive, elabStmt_scalar ctx fragment owned s _ hs]
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    exact elabBlock_scalar { ctx with sl, env } fragment owned rest after hr
termination_by structural body
end

/-- In a program of scalar functions, a parameterless function with a scalar
body and no destructor-owned slots elaborates to itself, whatever its name, result and origin. Scalar locals
parsed from source satisfy the slot condition; names beginning with a
percent sign are reserved for the elaborator's hidden temporaries. -/
theorem elabFun_scalar (prog : Program) (fragment : ScalarFunctions prog) (fd : FunDecl)
    (params : fd.params = []) (h : scalarBlock fd.body = true) (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  obtain ⟨name, ps, result, body, origin⟩ := fd
  simp only at params h slots
  subst ps
  simp [elabFun, tempBlock_scalar prog _ 0 body h, elabBody, ownedParams, paramSlots, slots,
    MojoGrimoire.Check.union, drops]
  exact elabBlock_scalar _ fragment rfl body _ h

/-- A program of scalar functions with no destructor-owned locals is itself
the result of elaboration. The program's declaration order is preserved
for every representation of that order. -/
theorem elabProgram_scalar (prog : Program) (h : ScalarFunctions prog)
    (slots : ∀ fd ∈ prog.funs, declaredBlock fd.body = []) : elabProgram prog = prog := by
  obtain ⟨hs, funs⟩ := id h
  have same : prog.funs.map (elabFun prog) = prog.funs := by
    conv => rhs; rw [← List.map_id prog.funs]
    apply List.map_congr_left
    intro fd mem
    obtain ⟨params, -, body⟩ := scalarFun_parts (funs fd mem)
    exact elabFun_scalar prog h fd params body (slots fd mem)
  cases prog with
  | mk ss fs order =>
    simp only at hs same
    subst ss
    simp [elabProgram, same]

end MojoGrimoire.Soundness
