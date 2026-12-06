import MojoGrimoire.Soundness.ScalarProgram

/-!
Elaboration preserves scalar expressions when the function owns no slot
to destroy, as in a function of `Int` and `Bool` parameters and locals,
whose statements `MojoGrimoire.Soundness.ListElab` covers. Scalar
expressions make no calls with
temporary origins: a call runs a function that returns a value, never a
reference, and reads no getter late, and its scalar arguments elaborate to
themselves. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either. A `return` keeps its value: it moves a variable out
or computes an operation that keeps no owned slot alive.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- Naming temporary origins preserves a scalar expression and the set of temporaries. -/
theorem tempExpr_scalar (prog : Program) (fragment : ListFunctions prog) (env : TyEnv) (acc : Temps)
    (e : Expr) (h : scalarExpr e = true) : tempExpr prog env acc e = (e, acc) := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args =>
    have ha := scalarCall_args h
    have ht := tempArgs_scalar prog fragment env acc args ha
    cases hc : MojoGrimoire.Check.callSig prog f with
    | error => simp [tempExpr, refCallee, hc, Except.toOption, ht]
    | ok sig =>
      obtain ⟨fd, callee, rfl⟩ := fragment.signature hc
      simp [tempExpr, refCallee, hc, Except.toOption, MojoGrimoire.Check.funSig, callee.origin, ht]
  | .unary op a =>
    simp [tempExpr, tempExpr_scalar prog fragment env acc a h]
  | .binary op a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tempExpr, tempExpr_scalar prog fragment env acc a ha, tempExpr_scalar prog fragment env acc b hb]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- Naming temporaries in scalar arguments, with no temporary origin
parameter, preserves the arguments in order. -/
theorem tempArgs_scalar (prog : Program) (fragment : ListFunctions prog) (env : TyEnv) (acc : Temps)
    (args : List Expr) (h : scalarArgs args = true) : tempArgs prog env [] acc args = (args, acc) := by
  match args with
  | [] => rfl
  | a :: rest =>
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempArgs, tempExpr_scalar prog fragment env acc a ha, wrapTemp,
      tempArgs_scalar prog fragment env acc rest hr]
termination_by structural args
end

/-- A scalar expression in a program with no structs reads no getter late. -/
theorem scalar_not_late {prog : Program} (noStructs : prog.structs = []) (e : Expr)
    (h : scalarExpr e = true) : lateValue prog e = false ∧ isGetter prog e = false := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | contradiction | skip
  simp [lateValue, isGetter, MojoGrimoire.Soundness.lateGetter_nil noStructs]

/-- Assigning a scalar expression to a variable, in a program of scalar
functions, adds no destruction for a call's result: a call returns a
value that needs none. -/
theorem throughRef_scalar (ctx : Ctx) (fragment : ListFunctions ctx.prog) (x : Name) (e : Expr)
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
          obtain ⟨fd, callee, rfl⟩ := fragment.signature hc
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
theorem elabExpr_scalar (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (top : Bool) (e : Expr) (after : List Place) (h : scalarExpr e = true) :
    (elabExpr ctx top e after).out = e := by
  match e with
  | .int _ | .bool _ | .place (.var _) => rfl
  | .call f args =>
    have ha := scalarCall_args h
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
      elabOps_scalar ctx noStructs owned args _ [] ha]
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
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction
termination_by structural e

/-- With no owned slots to destroy, elaborating scalar operands keeps
them in order. -/
theorem elabOps_scalar (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (es : List Expr) (after held : List Place) (h : scalarArgs es = true) :
    (elabOps ctx es after held).out = es := by
  match es with
  | [] => rfl
  | e :: rest =>
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [elabOps, (scalar_not_late noStructs e he).1, (scalar_not_late noStructs e he).2,
      Bool.false_eq_true, ite_false, elabExpr_scalar ctx noStructs owned false e _ he,
      elabOps_scalar ctx noStructs owned rest after held hr]
termination_by structural es
end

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
theorem assign_scalar (ctx : Ctx) (fragment : ListFunctions ctx.prog) (owned : ctx.owned = [])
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
  | .int _ | .bool _ | .call .. | .unary .. | .binary .. =>
    simp [elabReturn, opKeep, directOf, locOperand, owned, diff, (scalar_not_late noStructs _ h).2,
      (scalar_not_late noStructs _ h).1, elabExpr_scalar ctx noStructs owned false _ _ h]
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .str _ | .transfer _
  | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp .. =>
    contradiction

end MojoGrimoire.Soundness
