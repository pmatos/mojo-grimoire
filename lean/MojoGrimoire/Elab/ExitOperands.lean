import MojoGrimoire.Elab.ExitSlots
import MojoGrimoire.Elab.LoadUses

/-!
The targets of `break` and `continue` affect the live slots at those
statements. They do not affect which slots an operand moves, consumes,
borrows or reads. These equalities let the two elaborations use different
orders for the lists of live slots at a loop's exits (#990).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

variable (sl : Slots) (x : Exits)

mutual
theorem indexMoves_exits (p : Place) (b : Bool) :
    indexMoves {sl with exits := x} p b = indexMoves sl p b := by
  cases p <;> simp only [indexMoves, indexMoves_exits, moves_exits]
termination_by structural p

theorem moves_exits (e : Expr) (b : Bool) : moves {sl with exits := x} e b = moves sl e b := by
  cases e <;> simp only [moves, indexMoves_exits, moves_exits, movesList_exits] <;> rfl
termination_by structural e

theorem movesList_exits (es : List Expr) (b : Bool) :
    movesList {sl with exits := x} es b = movesList sl es b := by
  cases es <;> simp only [movesList, moves_exits, movesList_exits]
termination_by structural es
end

theorem movesStmt_exits (s : Stmt) (b : Bool) :
    movesStmt {sl with exits := x} s b = movesStmt sl s b := by
  unfold movesStmt
  split <;> simp only [moves_exits, movesList_exits, indexMoves_exits]

theorem dying_exits (s : Stmt) (gone after : List Place) :
    dying {sl with exits := x} s gone after = dying sl s gone after := by
  have h : usesStmt {sl with exits := x} s = usesStmt sl s := by
    cases s <;> simp only [usesStmt, uses_exits, discardUses_exits, indexUses_exits, usesList_exits] <;> try rfl
    case decl _ _ init => cases init <;> simp only [declUses, usesOpt, uses_exits] <;> rfl
    case refDecl _ e => cases e <;> simp only [bindUses, uses_exits, indexUses_exits]
    case expr e => cases e <;> simp only [locatedUses, indexUses_exits] <;> rfl
  rw [dying, dying, h, movesStmt_exits]
  rfl

mutual
theorem mustWrite_exits (s : Stmt) :
    mustWrite {sl with exits := x} s = mustWrite sl s := by
  cases s <;> simp only [mustWrite, mustWriteBlock_exits] <;> rfl
termination_by structural s

theorem mustWriteBlock_exits (b : List Stmt) (after : List Place) :
    mustWriteBlock {sl with exits := x} b after = mustWriteBlock sl b after := by
  match b with
  | [] | .ret _ :: _ => rfl
  | s :: rest =>
    cases s <;> simp only [mustWriteBlock, mustWrite_exits, mustWriteBlock_exits]
termination_by structural b
end

theorem slots_exits (prog : Program) (env : TyEnv) :
    (∀ es, placeSlots prog {sl with exits := x} env es = placeSlots prog sl env es) ∧
      ∀ e, argSlots prog {sl with exits := x} env e = argSlots prog sl env e := by
  constructor
  · intro es
    induction es using placeSlots.induct
      (motive_2 := fun e => argSlots prog {sl with exits := x} env e = argSlots prog sl env e) with
    | case5 e h₁ h₂ h₃ h₄ => rw [argSlots.eq_5 _ _ _ _ h₁ h₂ h₃ h₄, argSlots.eq_5 _ _ _ _ h₁ h₂ h₃ h₄, locSlots_exits]
    | _ => simp only [placeSlots, argSlots, locSlots_exits, *] <;> rfl
  · intro e
    induction e using argSlots.induct
      (motive_1 := fun es => placeSlots prog {sl with exits := x} env es = placeSlots prog sl env es) with
    | case5 e h₁ h₂ h₃ h₄ => rw [argSlots.eq_5 _ _ _ _ h₁ h₂ h₃ h₄, argSlots.eq_5 _ _ _ _ h₁ h₂ h₃ h₄, locSlots_exits]
    | _ => simp only [placeSlots, argSlots, locSlots_exits, *] <;> rfl

theorem placeSlots_exits (prog : Program) (env : TyEnv) (es : List Expr) :
    placeSlots prog {sl with exits := x} env es = placeSlots prog sl env es :=
  (slots_exits sl x prog env).1 es

theorem argSlots_exits (prog : Program) (env : TyEnv) (e : Expr) :
    argSlots prog {sl with exits := x} env e = argSlots prog sl env e :=
  (slots_exits sl x prog env).2 e

theorem transferredArgs_exits (b : Bool) (ps : List Param) (es : List Expr) :
    transferredArgs {sl with exits := x} b ps es = transferredArgs sl b ps es := by
  induction ps generalizing es with
  | nil => rfl
  | cons p ps ih => cases es <;> simp only [transferredArgs, ih] <;> rfl

/-- Change only the slots live at each exit destination. -/
def Ctx.withExits (ctx : Ctx) (targets : Exits) : Ctx :=
  {ctx with sl := {ctx.sl with exits := targets}}

variable (ctx : Ctx)

theorem withExits_sl : (ctx.withExits x).sl = {ctx.sl with exits := x} := rfl
theorem withExits_prog : (ctx.withExits x).prog = ctx.prog := rfl
theorem inTurn_exits (e : Expr) : (ctx.withExits x).inTurn e = ctx.inTurn e := rfl
/-- What a literal takes from its elements (`literalMoved`) does not
depend on them. -/
theorem literalMoved_exits (t : Ty) (es : List Expr) :
    literalMoved (ctx.withExits x) t es = literalMoved ctx t es :=
  transferredArgs_exits ..
theorem valueOf_exits (e : Expr) : (ctx.withExits x).valueOf e = (ctx.valueOf e).withExits x := rfl
theorem plain_exits : (ctx.withExits x).plain = ctx.plain.withExits x := by
  unfold Ctx.plain Ctx.withExits; split <;> rfl

mutual
theorem consumedIn_exits (e : Expr) (b : Bool) :
    consumedIn (ctx.withExits x) e b = consumedIn ctx e b := by
  cases e <;> simp only [consumedIn, consumedIn_exits, consumedList_exits, consumedIndex_exits] <;> rfl
termination_by structural e

theorem consumedList_exits (es : List Expr) (b : Bool) :
    consumedList (ctx.withExits x) es b = consumedList ctx es b := by
  cases es <;> simp only [consumedList, consumedIn_exits, consumedList_exits]
termination_by structural es

theorem consumedIndex_exits (p : Place) (b : Bool) :
    consumedIndex (ctx.withExits x) p b = consumedIndex ctx p b := by
  cases p <;> simp only [consumedIndex, consumedIn_exits, consumedIndex_exits]
termination_by structural p
end

theorem transferredIn_exits (e : Expr) :
    transferredIn (ctx.withExits x) e = transferredIn ctx e := by
  simp only [transferredIn, withExits_sl, moves_exits, consumedIn_exits]

theorem partlyMoved_exits (s : Stmt) :
    partlyMoved (ctx.withExits x) s = partlyMoved ctx s := by
  simp only [partlyMoved, withExits_sl, movesStmt_exits, consumedIn_exits,
    consumedIndex_exits, consumedList_exits]

theorem locOperand_exits (e : Expr) (m : Bool) :
    locOperand (ctx.withExits x) e m = locOperand ctx e m := by
  simp only [locOperand, withExits_sl, locSlots_exits]
  rfl

theorem loadPlaces_exits (e : Expr) : loadPlaces (ctx.withExits x) e = loadPlaces ctx e := by
  simp only [loadPlaces, withExits_sl, locSlots_exits, placeSlots_exits, argSlots_exits]
  rfl

theorem literalReads_exits (e : Expr) : literalReads (ctx.withExits x) e = literalReads ctx e := by
  have h : loadPlaces (ctx.withExits x) = loadPlaces ctx := funext fun _ => loadPlaces_exits ..
  simp only [literalReads, h]

theorem directOf_exits (e : Expr) (m : Bool) : directOf (ctx.withExits x) e m = directOf ctx e m := by
  induction e, m using directOf.induct ctx <;>
    simp only [directOf, withExits_prog, withExits_sl, placeSlots_exits, argSlots_exits, locOperand_exits, *] <;> rfl

theorem directArgs_exits (es : List Expr) (ms : List Bool) :
    directArgs (ctx.withExits x) es ms = directArgs ctx es ms := by
  induction es, ms using directArgs.induct <;> simp only [directArgs, directOf_exits, *] <;> rfl

theorem comparedArgs_exits (es : List Expr) (ms : List Bool) :
    comparedArgs (ctx.withExits x) es ms = comparedArgs ctx es ms := by
  simp only [comparedArgs, directArgs_exits]
  rfl

theorem methodArgs_exits (p : Place) (m : Name) (es : List Expr) (ms : List Bool) :
    methodArgs (ctx.withExits x) p m es ms = methodArgs ctx p m es ms := by
  simp only [methodArgs, directArgs_exits, comparedArgs_exits]
  rfl

theorem placeUses_exits (es : List Expr) : placeUses (ctx.withExits x) es = placeUses ctx es := by
  induction es <;> simp only [placeUses, withExits_sl, placeSlots_exits, directOf_exits, *] <;> rfl

theorem lateUses_exits (es : List Expr) : lateUses (ctx.withExits x) es = lateUses ctx es := by
  have h : literalReads (ctx.withExits x) = literalReads ctx := funext fun _ => literalReads_exits ..
  simp only [lateUses, placeUses_exits, h]
  rfl

theorem mutHeld_exits (es : List Expr) (ps : List Param) :
    mutHeld (ctx.withExits x) es ps = mutHeld ctx es ps := by
  have h (e : Expr) : mutUse (ctx.withExits x) e = mutUse ctx e := by
    cases e <;> simp only [mutUse, withExits_prog, lateUses_exits]
  induction es generalizing ps <;> cases ps <;> simp only [mutHeld, withExits_prog, *]

mutual
theorem rereads_exits (prog : Program) (e : Expr) :
    rereads prog {sl with exits := x} e = rereads prog sl e := by
  cases e <;> simp only [rereads, rereads_exits, rereadIndices_exits, rereadsList_exits] <;> rfl
termination_by structural e

theorem rereadIndices_exits (prog : Program) (p : Place) :
    rereadIndices prog {sl with exits := x} p = rereadIndices prog sl p := by
  cases p <;> simp only [rereadIndices, rereadIndices_exits, rereads_exits]
termination_by structural p

theorem rereadsList_exits (prog : Program) (es : List Expr) :
    rereadsList prog {sl with exits := x} es = rereadsList prog sl es := by
  cases es <;> simp only [rereadsList, rereads_exits, rereadsList_exits]
termination_by structural es
end

theorem backReads_exits (es : List Expr) (ps : List Param) :
    backReads (ctx.withExits x) es ps = backReads ctx es ps := by
  induction es generalizing ps <;> cases ps <;>
    simp only [backReads, withExits_prog, withExits_sl, rereads_exits, placeUses_exits, *]

theorem getterKeeps_exits (e : Expr) : getterKeeps (ctx.withExits x) e = getterKeeps ctx e := by
  simp only [getterKeeps, locOperand_exits]
  rfl

theorem opKeep_exits (e : Expr) : opKeep (ctx.withExits x) e = opKeep ctx e := by
  simp only [opKeep, directOf_exits, locOperand_exits]
  rfl

theorem loadUses_exits : loadUses (ctx.withExits x) = loadUses ctx := by
  funext e
  cases e <;> simp only [loadUses, literalReads_exits, loadPlaces_exits, placeUses_exits,
    withExits_sl, locSlots_exits] <;> rfl

end MojoGrimoire.Elab
