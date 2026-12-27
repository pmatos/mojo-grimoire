import MojoGrimoire.Elab.ExitOperands
import MojoGrimoire.Elab.Assign

/-!
Changing the destinations of loop exits leaves operations unchanged.
This includes the operations in indices and those whose operands are
read after a later operand has already been evaluated (#990).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

variable (x : Exits)

/-- What an operation takes at its last use does not depend on the exits. -/
theorem givenLast_exits (prog : Program) (sl : Slots) (env : TyEnv) (x : Exits) (e : Expr) (post : List Place) :
    givenLast prog { sl with exits := x } env e post = givenLast prog sl env e post := by
  simp only [givenLast, uses_exits]

theorem opAt_exits (ctx : Ctx) (top : Bool) (src e : Expr) (u pre post inner moved : List Place) :
    Elaborated.opAt (ctx.withExits x) top src e u pre post inner moved =
      Elaborated.opAt ctx top src e u pre post inner moved := by
  simp only [Elaborated.opAt, endDrops, withExits_sl, givenLast_exits, locSlots_exits]
  rfl

theorem referents_exits (ctx : Ctx) (e : Expr) (kept : List Place) :
    referents (ctx.withExits x) e kept = referents ctx e kept := by
  simp only [referents, withExits_sl, locSlots_exits]
  rfl

theorem indexExpr_exits (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr)
    (due : List Place) (defer : Bool) :
    indexExpr (ctx.withExits x) e keep b i due defer = indexExpr ctx e keep b i due defer := by
  simp only [indexExpr, indexEarly, withExits_sl, uses_exits, transferredIn_exits]
  rfl

theorem elementDrops_exits (ctx : Ctx) (es : List Expr) (pre : List Place) :
    elementDrops (ctx.withExits x) es pre = elementDrops ctx es pre := by
  simp only [elementDrops, operandLoads, loadUses_exits, locOperand_exits]
  rfl

mutual
theorem elabExpr_exits (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    elabExpr (ctx.withExits x) top e after = elabExpr ctx top e after := by
  have inputs (src : Expr) : copyInputs (ctx.withExits x) src = copyInputs ctx src := by
    cases src <;> simp only [copyInputs, withExits_sl] <;> rfl
  have copies (src : Expr) (es : List Expr) (pre : List Place) :
      copyDrops (ctx.withExits x) src es pre = copyDrops ctx src es pre := by
    simp only [copyDrops, copyGroups, pendingLoads, operandLoads, inputs, loadUses_exits, locOperand_exits]
    rfl
  have first (src : Expr) (es : List Expr) (pre : List Place) :
      copiesFirst (ctx.withExits x) src es pre = copiesFirst ctx src es pre := by
    simp only [copiesFirst, operandLoads, inputs, loadUses_exits, locOperand_exits]
    rfl
  have turns (src : Expr) (es : List Expr) (order : OperandOrder) :
      refFirst (ctx.withExits x) src es order = refFirst ctx src es order := by
    simp only [refFirst, inputs]
    rfl
  cases e <;> simp only [elabExpr, turns, elementDrops_exits, elabOps_exits, elabExpr_exits, elabPlaceSum_exits, elabLate_exits,
    elabWrapped_exits,
    directArgs_exits, comparedArgs_exits, methodArgs_exits, namedList_exits, mutHeld_exits, backReads_exits, directOf_exits, locOperand_exits, opKeep_exits, placeUses_exits,
    literalReads_exits, opAt_exits, transferredIn_exits, withExits_sl, uses_exits,
    transferredArgs_exits, literalMoved_exits, refSlots_exits, copies, first, inTurn_exits, firstLoadUses, secondLoadUses, laterLoadUses,
    getterFirst, loadUses_exits, lateUses_exits] <;> rfl
termination_by structural e

theorem elabOps_exits (ctx : Ctx) (es : List Expr) (after held : List Place) {order : OperandOrder}
    (copies : List (List Place)) {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    elabOps (ctx.withExits x) es after held copies order backs live turns =
      elabOps ctx es after held copies order backs live turns := by
  cases es <;> simp only [elabOps, elabOps_exits, elabLate_exits, elabExpr_exits, argLoads,
    loadUses_exits, placeUses_exits, literalReads_exits, lateUses_exits, getterKeeps_exits, inTurn_exits,
    valueOf_exits, plain_exits] <;> rfl
termination_by structural es

theorem elabLate_exits (ctx : Ctx) (e : Expr) (after held due : List Place) :
    elabLate (ctx.withExits x) e after held due = elabLate ctx e after held due := by
  cases e <;> simp only [elabLate, getterPlan, elementDrops_exits, literalMoved_exits, elabOps_exits, elabLate_exits, placeUses_exits, literalReads_exits, directArgs_exits, opAt_exits, transferredIn_exits,
    withExits_sl, uses_exits, elabWrapped_exits] <;> rfl
termination_by structural e

theorem elabWrapped_exits (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) :
    elabWrapped (ctx.withExits x) w pre early post after held due =
      elabWrapped ctx w pre early post after held due := by
  cases w with
  | place p =>
    cases p <;> simp only [elabWrapped, elemPlan, getterPlan, elemOut, elabExpr_exits, elabLate_exits,
      elabPlaceSum_exits, placeUses_exits, directArgs_exits, getterKeeps_exits, transferredIn_exits,
      indexUses_exits, withExits_sl, uses_exits] <;> rfl
  | _ => simp only [elabWrapped, transferredIn_exits, withExits_sl, uses_exits] <;> rfl
termination_by structural w

theorem elabPlaceSum_exits (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    elabPlaceSum (ctx.withExits x) p after defer = elabPlaceSum ctx p after defer := by
  have cfg (owned : List Place) :
      {ctx.withExits x with owned, indexOwned := true} = Ctx.withExits {ctx with owned, indexOwned := true} x := rfl
  cases p <;> simp only [elabPlaceSum, elabPlaceSum_exits, referents_exits, cfg, elabExpr_exits, indexEarlyOf] <;> rfl
termination_by structural p
end

theorem elabPlace_exits (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    elabPlace (ctx.withExits x) p after defer = elabPlace ctx p after defer := by
  simp only [elabPlace, elabPlaceSum_exits]

variable (ctx : Ctx)

theorem borrowOf_exits (e : Expr) (m : Bool) : borrowOf (ctx.withExits x) e m = borrowOf ctx e m := by
  induction e, m using borrowOf.induct <;>
    simp only [borrowOf, withExits_sl, expandPlace_exits, refPlaces_exits, *] <;> rfl

theorem borrowArgs_exits (es : List Expr) (ms : List Bool) :
    borrowArgs (ctx.withExits x) es ms = borrowArgs ctx es ms := by
  induction es, ms using borrowArgs.induct <;> simp only [borrowArgs, borrowOf_exits, *]

theorem buildPlaces_exits (e : Expr) : buildPlaces (ctx.withExits x) e = buildPlaces ctx e := by
  simp only [buildPlaces, byRefPlaces, withExits_sl, expandPlace_exits, borrowArgs_exits]
  rfl

theorem copiedReferent_exits (e : Expr) : copiedReferent (ctx.withExits x) e = copiedReferent ctx e := by
  simp only [copiedReferent, withExits_sl, refPlaces_exits]
  rfl

theorem diesFirst_exits (p : Place) (e : Expr) (qs : List Place) (copied : Bool) :
    diesFirst (ctx.withExits x) p e qs copied = diesFirst ctx p e qs copied := by
  simp only [diesFirst, replacePlaces, withExits_sl, expandPlace_exits]
  rfl

theorem buildInPlace_exits (p : Place) (e e' : Expr) :
    buildInPlace (ctx.withExits x) p e e' = buildInPlace ctx p e e' := by
  simp only [buildInPlace, buildPlaces_exits, copiedReferent_exits, diesFirst_exits]
  rfl

theorem keptSlots_exits : keptSlots (ctx.withExits x) = keptSlots ctx := by
  funext e
  cases e <;> simp only [keptSlots, withExits_sl, locSlots_exits] <;> rfl

theorem storedSlots_exits (e : Expr) : storedSlots (ctx.withExits x) e = storedSlots ctx e := by
  cases e <;> simp only [storedSlots, keptSlots_exits, withExits_sl, locSlots_exits] <;> rfl

theorem mayRefer_exits (p : Place) (e : Expr) : mayRefer (ctx.withExits x) p e = mayRefer ctx p e := by
  simp only [mayRefer, withExits_sl, refPlaces_exits]
  rfl

theorem copiesLast_exits (p : Place) (e : Expr) :
    copiesLast (ctx.withExits x) p e = copiesLast ctx p e := by
  simp only [copiesLast, mayRefer_exits]
  rfl

theorem stored_exits (last : Bool) (e : Expr) :
    (ctx.withExits x).stored last e = (ctx.stored last e).withExits x := rfl

theorem bound_exits : (ctx.withExits x).bound = ctx.bound.withExits x := rfl

theorem replacesField_exits (p : Place) (e : Expr) :
    replacesField (ctx.withExits x) p e = replacesField ctx p e := by
  simp only [replacesField, mayRefer_exits, withExits_sl]
  rfl

theorem storeSplit_exits (p : Place) (e e' : Expr) (d : List Place) :
    storeSplit (ctx.withExits x) p e e' d = storeSplit ctx p e e' d := by
  simp only [storeSplit, topDirect, topReads, copiesLast_exits, mayRefer_exits, withExits_sl, locSlots_exits, refPlaces_exits]
  rfl

theorem lateIndexSlots_exits (g : Bool) (p : Place) :
    lateIndexSlots (ctx.withExits x) g p = lateIndexSlots ctx g p := by
  have loads : loadPlaces (ctx.withExits x) = loadPlaces ctx := funext fun _ => loadPlaces_exits ..
  have stored : storedSlots (ctx.withExits x) = storedSlots ctx := funext fun _ => storedSlots_exits ..
  have typed (q : Place) : placeTyOf (ctx.withExits x).prog (ctx.withExits x).env q = placeTyOf ctx.prog ctx.env q := rfl
  induction p using lateIndexSlots.induct (ctx := ctx) (getters := g) <;> simp_all only [lateIndexSlots] <;> rfl

theorem elabAssignWith_exits (old : List Place) (p : Place) (e : Expr) (after : List Place) :
    elabAssignWith (ctx.withExits x) old p e after = elabAssignWith ctx old p e after := by
  have loads : loadPlaces (ctx.withExits x) = loadPlaces ctx := funext fun _ => loadPlaces_exits ..
  simp only [elabAssignWith, loads, copiesLast_exits, mayRefer_exits, replacesField_exits, lateIndexSlots_exits,
    storeSplit_exits, buildInPlace_exits, buildPlaces_exits, stored_exits, elabExpr_exits, elabPlace_exits,
    storedSlots_exits, keptSlots_exits, consumedIn_exits, consumedIndex_exits, partlyMoved_exits, withExits_sl,
    uses_exits, locSlots_exits, dying_exits, moves_exits]
  rfl

theorem elabPrintOps_exits (args : List Expr) (A : List Place) (es : List Expr) :
    elabPrintOps (ctx.withExits x) args A es = elabPrintOps ctx args A es := by
  induction es <;> simp only [elabPrintOps, literalReads_exits, placeUses_exits, elabLate_exits,
    laterLoadUses, loadUses_exits, withExits_sl, usesList_exits, elabExpr_exits, *] <;> rfl

theorem elabPrintArgs_exits (args : List Expr) (after : List Place) :
    elabPrintArgs (ctx.withExits x) args after = elabPrintArgs ctx args after := by
  have keeps : getterKeeps (ctx.withExits x) = getterKeeps ctx :=
    funext fun e => by simp only [getterKeeps_exits]
  simp only [elabPrintArgs, elabPrintOps_exits, placeUses_exits, keeps]
  rfl

end MojoGrimoire.Elab
