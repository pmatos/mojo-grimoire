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
theorem tempArgs_scalar (prog : Program) (fragment : ListFunctions prog) (env : TyEnv) (acc : Temps)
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

/-- A scalar expression whose calls run no code of a struct reads no
getter late. -/
theorem scalar_not_late {prog : Program} (e : Expr) (free : callsFree prog e = true)
    (h : scalarExpr e = true) : lateValue prog e = false ∧ isGetter prog e = false := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | contradiction | skip
  simp [lateValue, isGetter, lateGetter_free (callsFree_call free).1]

/-- Assigning a scalar expression whose calls run no code of a struct to a
variable, in a program of the fragment, adds no destruction for a
call's result: such a call returns a value that needs none. -/
theorem throughRef_scalar (ctx : Ctx) (fragment : ListFunctions ctx.prog) (x : Name) (e : Expr)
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

/-- A scalar expression reads no literal places, since none of its forms
is a literal. -/
theorem literalReads_scalar (ctx : Ctx) {e : Expr} (h : scalarExpr e = true) :
    literalReads ctx e = [] := by
  cases e <;> first | rfl | contradiction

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
      Bool.false_eq_true, ite_false, literalReads_scalar ctx he, MojoGrimoire.Check.union, List.filter_nil, List.append_nil,
      elabExpr_scalar ctx owned false e _ fe he,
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
theorem assign_scalar (ctx : Ctx) (fragment : ListFunctions ctx.prog) (owned : ctx.owned = [])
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

end MojoGrimoire.Soundness
