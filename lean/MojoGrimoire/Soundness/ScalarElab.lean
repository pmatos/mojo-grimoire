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
theorem tempExpr_scalar (prog : Program) (fragment : StructFunctions prog) (env : TyEnv) (acc : Temps)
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
theorem tempArgs_scalar (prog : Program) (fragment : StructFunctions prog) (env : TyEnv) (acc : Temps)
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

/-- Assignment with no owned slots has no destruction to schedule before the store. -/
theorem split_no_owned (ctx : Ctx) (owned : ctx.owned = []) (p : Place) (e out : Expr) :
    storeSplit ctx p e out [] = none ∨ storeSplit ctx p e out [] = some [] := by
  suffices h : (storeSplit ctx p e out []).getD [] = [] by
    cases hs : storeSplit ctx p e out [] <;> simp_all
  unfold storeSplit
  simp only [owned, List.contains_nil, Bool.false_eq_true, ite_false, List.filter_nil]
  repeat' split
  all_goals rfl

end MojoGrimoire.Soundness
