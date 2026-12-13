import MojoGrimoire.Check.Elaboration

/-!
Folding looks at source values throughout a program. The elaborator inserts
ownership operations but preserves each value seen by this diagnostic.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

namespace FoldPreservation

mutual
theorem folding_strip (e : Expr) : Expr.folding (stripExpr e) = Expr.folding e := by
  match e with
  | .int _ | .bool _ | .str _ => rfl
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => simp [stripExpr, Expr.folding, folding_strip a]
  | .binary op a b => simp [stripExpr, Expr.folding, folding_strip a, folding_strip b]
  | .call _ es | .list _ es | .listInit _ es => simp [stripExpr, Expr.folding, listFolds_strip es]
  | .place p | .copy p | .transfer p => simp [stripExpr, Expr.folding, placeFolds_strip p]
  | .method p _ es => simp [stripExpr, Expr.folding, placeFolds_strip p, listFolds_strip es]
  | .funRef _ => rfl
  | .callValue _ c es => simp [stripExpr, Expr.folding, folding_strip c, listFolds_strip es]
termination_by structural e

theorem listFolds_strip (es : List Expr) : Expr.listFolds (stripExprs es) = Expr.listFolds es := by
  match es with
  | [] => rfl
  | e :: rest => simp [stripExprs, Expr.listFolds, folding_strip e, listFolds_strip rest]
termination_by structural es

theorem placeFolds_strip (p : Place) : Place.folds (stripPlace p) = Place.folds p := by
  match p with
  | .var _ => rfl
  | .field q _ | .transferred q => simp [stripPlace, Place.folds, placeFolds_strip q]
  | .index q i => simp [stripPlace, Place.folds, placeFolds_strip q, folding_strip i]
termination_by structural p
end

/-- Erasure-equivalent expressions have identical compiler and runtime
integer values, constant truth values, and folded-code diagnostics. -/
theorem folding_of_strip_eq {a b : Expr} (h : stripExpr a = stripExpr b) :
    Expr.folding a = Expr.folding b := by rw [← folding_strip a, h, folding_strip]

theorem listFolds_of_strip_eq {as bs : List Expr} (h : stripExprs as = stripExprs bs) :
    Expr.listFolds as = Expr.listFolds bs := by rw [← listFolds_strip as, h, listFolds_strip]

theorem placeFolds_of_strip_eq {p q : Place} (h : stripPlace p = stripPlace q) :
    Place.folds p = Place.folds q := by rw [← placeFolds_strip p, h, placeFolds_strip]

theorem folds_append (a b : List Stmt) : blockFolds (a ++ b) = (blockFolds a || blockFolds b) := by
  induction a with
  | nil => simp [blockFolds]
  | cons s rest ih => simp [blockFolds, ih, Bool.or_assoc]

theorem folds_dropList (l : List Place) (ifPresent : Place → Bool) :
    blockFolds (l.map fun p => if ifPresent p then .dropIfPresent p else .drop p) = false := by
  induction l with
  | nil => rfl
  | cons p rest ih => cases h : ifPresent p <;> simp [blockFolds, Stmt.folds, h, ih]

theorem folds_drops (owned d : List Place) (ifPresent : Place → Bool) :
    blockFolds (drops owned d ifPresent) = false := by
  unfold drops
  exact folds_dropList _ ifPresent

theorem folds_dropsAfter (ctx : Ctx) (kept d : List Place) (ifPresent : Place → Bool) :
    blockFolds (dropsAfter ctx kept d ifPresent) = false := by
  unfold dropsAfter
  split <;> simp [folds_drops, folds_append]

theorem folds_assign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) :
    blockFolds (elabAssign ctx p e after) = Stmt.folds (.assign p e) := by
  simp only [elabAssign]
  split <;> simp [blockFolds, Stmt.folds, folds_append, folds_drops, folds_dropsAfter,
    folding_of_strip_eq (stripExpr_beforeStore ..), folding_of_strip_eq (stripExpr_buildInPlace ..),
    folding_of_strip_eq (stripExpr_elabExpr ..), placeFolds_of_strip_eq (stripPlace_elabPlace ..)]

mutual
theorem folds_elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) :
    blockFolds (elabStmt ctx s after) = Stmt.folds s := by
  match s with
  | .ifElse _ _ _ | .whileLoop _ _ =>
    simp [elabStmt, elabStmtLive, blockFolds, Stmt.folds, condFolds, folds_append, folds_drops,
      folds_elabBlockLive, folding_of_strip_eq (stripExpr_elabExpr ..)]
  | .ret value =>
    cases value <;> simp [elabStmt, elabStmtLive, blockFolds, Stmt.folds, folding_of_strip_eq (stripExpr_elabReturn ..)]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => simp [elabStmt, elabStmtLive, blockFolds, Stmt.folds]
  | .decl x t init =>
    cases init <;> simp [elabStmt, elabStmtLive, blockFolds, Stmt.folds, folds_dropsAfter,
      folding_of_strip_eq (stripExpr_elabExpr ..)]
  | .assign p e => simp [elabStmt, elabStmtLive, folds_assign]
  | .refDecl .. | .expr _ | .discard _ =>
    simp [elabStmt, elabStmtLive, blockFolds, Stmt.folds, folds_dropsAfter,
      folding_of_strip_eq (stripExpr_elabExpr ..)]
  | .print _ =>
    simp [elabStmt, elabStmtLive, elabPrintArgs, blockFolds, Stmt.folds, folds_dropsAfter,
      listFolds_of_strip_eq (stripExprs_elabPrintOps ..)]

theorem folds_elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) :
    blockFolds (elabBlockLive ctx b after).2 = blockFolds b := by
  match b with
  | [] => simp [elabBlockLive, blockFolds]
  | s :: rest =>
    simp only [elabBlockLive, blockFolds, folds_append, folds_elabBlockLive _ rest after]
    split <;> simp [blockFolds, elabStmtLive_snd, folds_elabStmt]
end

theorem folds_elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    blockFolds (elabBody prog sl env params body entry) = blockFolds body := by
  simp [elabBody_live, folds_append, folds_drops, folds_elabBlockLive]

theorem folds_tempDecls (ds : List (Nat × Ty)) : blockFolds (tempDecls ds) = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [tempDecls, List.map_cons, List.reverse_cons, folds_append] at *
    simp [ih, blockFolds, Stmt.folds]

theorem folds_withTemps (s : Stmt) (acc : Temps) : blockFolds (withTemps s acc).1 = Stmt.folds s := by
  simp [withTemps, folds_append, folds_tempDecls, blockFolds]

mutual
theorem folds_tempStmt (prog : Program) (env : TyEnv) (k : Nat) (s : Stmt) :
    blockFolds (tempStmt prog env k s).1 = Stmt.folds s := by
  match s with
  | .decl _ _ (some _) | .refDecl .. | .expr _ | .discard _ | .ret (some _) =>
    simp [tempStmt, folds_withTemps, Stmt.folds, folding_of_strip_eq (stripExpr_tempExpr ..)]
  | .assign .. => simp [tempStmt, folds_withTemps, Stmt.folds, folding_of_strip_eq (stripExpr_tempExpr ..),
      placeFolds_of_strip_eq (stripPlace_tempPlace ..)]
  | .print _ => simp [tempStmt, folds_withTemps, Stmt.folds, listFolds_of_strip_eq (stripExprs_tempArgs ..)]
  | .ifElse .. | .whileLoop .. =>
    simp [tempStmt, folds_append, folds_tempDecls, blockFolds, Stmt.folds, condFolds,
      folding_of_strip_eq (stripExpr_tempExpr ..), folds_tempBlock]
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ =>
    simp [tempStmt, blockFolds, Stmt.folds]

theorem folds_tempBlock (prog : Program) (env : TyEnv) (k : Nat) (b : List Stmt) :
    blockFolds (tempBlock prog env k b).1 = blockFolds b := by
  match b with
  | [] => simp [tempBlock, blockFolds]
  | s :: rest => simp [tempBlock, blockFolds, folds_append, folds_tempStmt, folds_tempBlock]
end

end FoldPreservation

open FoldPreservation

/-- Skipping the entry drop of the out result keeps the dead constant tests. -/
theorem folds_skipEntry (r : Name) (b : List Stmt) : blockFolds (skipEntry r b) = blockFolds b := by
  induction b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      cases p with
      | var x =>
        simp only [skipEntry]
        split <;> simp [blockFolds, Stmt.folds, ih]
      | field q f => rfl
      | index q i => rfl
      | transferred q => rfl
    | _ => rfl

theorem folds_insertRead (xs : List Name) (ops : List Place) (s : Stmt) (hs : (dropOf s).isSome)
    (l : List Stmt) : blockFolds (insertRead xs ops dropOf s l) = blockFolds (s :: l) := by
  have quiet : Stmt.folds s = false := by
    unfold dropOf at hs; split at hs <;> first | rfl | cases hs
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold insertRead
    split
    · simp only [blockFolds, ih, quiet, Bool.false_or]
    · rfl

mutual
theorem folds_readStmt (xs : Reads) (s : Stmt) : Stmt.folds (readStmt xs s) = Stmt.folds s := by
  match s with
  | .ifElse c a b =>
    simp [readStmt, Stmt.folds, condFolds, folding_of_strip_eq (stripExpr_readExpr xs c),
      folds_readBlock xs [] a, folds_readBlock xs [] b]
  | .whileLoop c b =>
    simp [readStmt, Stmt.folds, condFolds, folding_of_strip_eq (stripExpr_readExpr xs c), folds_readBlock xs [] b]
  | .decl x t (some e) | .refDecl x e | .expr e | .discard e | .ret (some e) =>
    simp [readStmt, Stmt.folds, folding_of_strip_eq (stripExpr_readExpr xs e)]
  | .decl _ _ none | .ret none => rfl
  | .assign p e =>
    simp [readStmt, Stmt.folds, folding_of_strip_eq (stripExpr_readExpr xs e),
      placeFolds_of_strip_eq (stripPlace_readPlace xs p)]
  | .print es => simp [readStmt, Stmt.folds, listFolds_of_strip_eq (stripExprs_readExprs xs es)]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => rfl
termination_by structural s

theorem folds_readBlock (xs : Reads) (ops : List Place) (b : List Stmt) :
    blockFolds (readBlock xs ops b) = blockFolds b := by
  match b with
  | [] => simp [readBlock]
  | s :: rest =>
    match h : dropOf s with
    | some q =>
      simp only [readBlock, h]
      rw [folds_insertRead xs.dying ops s (by simp [h])]
      simp [blockFolds, folds_readBlock xs ops rest]
    | none =>
      simp only [readBlock, h]
      simp [blockFolds, folds_readStmt xs s, folds_readBlock (xs.bind s) (xs.resolve (stmtOps xs.refFns s)) rest]
termination_by structural b
end

theorem folds_ordered (xs : Reads) (b : List Stmt) (c : Prop) [Decidable c] :
    blockFolds (if c then b else readBlock xs [] b) = blockFolds b := by
  split <;> simp [folds_readBlock]

/-- Whole-program elaboration preserves the diagnostic for dead constant
branches and disagreements between full and fixed-width integer folding.
The equality holds for all programs, before any checker premise. -/
theorem programFolds_elabProgram (prog : Program) : programFolds (elabProgram prog) = programFolds prog := by
  have hf (fd : FunDecl) : blockFolds (elabFun prog fd).body = blockFolds fd.body := by
    cases h : fd.resultOut with
    | none => simp [elabFun, h, folds_ordered, folds_elabBody, folds_tempBlock]
    | some p => simp [elabFun, h, folds_skipEntry, folds_ordered, folds_elabBody, folds_tempBlock]
  simp [programFolds, elabProgram, elabStruct, elabDeinit, Option.any_map, Function.comp_def,
    hf, folds_readBlock, folds_elabBody, folds_tempBlock]

end MojoGrimoire.Check
