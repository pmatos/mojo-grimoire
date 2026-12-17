import MojoGrimoire.Elab.Strip

/-!
Putting the fields of a parameter that dies field by field in the order
that each operation reads them only moves drops (`readBlock`), so it erases
to the block it starts from. With it, a program and its elaboration erase
to the same program (`stripProgram_elabProgram`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

/-- A drop erases to nothing. -/
theorem stripStmt_drop (s : Stmt) (hs : (dropOf s).isSome) : stripStmt s = [] := by
  cases s <;> simp_all [dropOf, stripStmt]

/-- Inserting a drop among drops erases to the same block. -/
theorem stripBlock_insertRead (xs : List Name) (ops : List (List Place)) (s : Stmt) (hs : (dropOf s).isSome)
    (l : List Stmt) : stripBlock (insertRead xs ops dropOf s l) = stripBlock (s :: l) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold insertRead
    split
    · simp only [stripBlock, ih, stripStmt_drop s hs, List.nil_append]
    · rfl

mutual
/-- Reordering drops in the indices of a place erases to the place. -/
theorem stripPlace_readPlace (xs : Reads) (p : Place) : stripPlace (readPlace xs p) = stripPlace p := by
  match p with
  | .var _ => rfl
  | .field q _ | .transferred q => simp [readPlace, stripPlace, stripPlace_readPlace xs q]
  | .deref _ e => simp [readPlace, stripPlace, stripExpr_readExpr xs e]
  | .index q i => simp [readPlace, stripPlace, stripPlace_readPlace xs q, stripExpr_readExpr xs i]
termination_by structural p

/-- Reordering the drops of an expression erases to the expression. -/
theorem stripExpr_readExpr (xs : Reads) (e : Expr) : stripExpr (readExpr xs e) = stripExpr e := by
  match e with
  | .int _ | .bool _ | .str _ => rfl
  | .place p | .transfer p | .copy p => simp [readExpr, stripExpr, stripPlace_readPlace xs p]
  | .call _ es | .list _ es | .listInit _ es => simp [readExpr, stripExpr, stripExprs_readExprs xs es]
  | .funRef _ => rfl
  | .callValue _ c es => simp [readExpr, stripExpr, stripExpr_readExpr xs c, stripExprs_readExprs xs es]
  | .method p _ es =>
    simp [readExpr, stripExpr, stripPlace_readPlace xs p, stripExprs_readExprs xs es]
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => simp [readExpr, stripExpr, stripExpr_readExpr xs a]
  | .binary _ a b => simp [readExpr, stripExpr, stripExpr_readExpr xs a, stripExpr_readExpr xs b]
termination_by structural e

/-- Reordering the drops of expressions erases to the expressions. -/
theorem stripExprs_readExprs (xs : Reads) (es : List Expr) :
    stripExprs (readExprs xs es) = stripExprs es := by
  match es with
  | [] => rfl
  | e :: rest => simp [readExprs, stripExprs, stripExpr_readExpr xs e, stripExprs_readExprs xs rest]
termination_by structural es
end

theorem stripExpr_comp_readExpr (xs : Reads) : stripExpr ∘ readExpr xs = stripExpr :=
  funext (stripExpr_readExpr xs)

mutual
/-- Reordering the drops of a statement erases to the statement. -/
theorem stripStmt_readStmt (xs : Reads) (s : Stmt) : stripStmt (readStmt xs s) = stripStmt s := by
  match s with
  | .ifElse c a b =>
    simp [readStmt, stripStmt, stripExpr_readExpr, stripBlock_readBlock xs [] a, stripBlock_readBlock xs [] b]
  | .whileLoop c b => simp [readStmt, stripStmt, stripExpr_readExpr, stripBlock_readBlock xs [] b]
  | .decl x t init => simp [readStmt, stripStmt, stripExpr_comp_readExpr]
  | .refDecl _ e | .expr e | .discard e => simp [readStmt, stripStmt, stripExpr_readExpr]
  | .assign p e => simp [readStmt, stripStmt, stripExpr_readExpr, stripPlace_readPlace]
  | .print es => simp [readStmt, stripStmt, stripExprs_readExprs]
  | .ret v => simp [readStmt, stripStmt, stripExpr_comp_readExpr]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => rfl
termination_by structural s

/-- Reordering the drops of a block erases to the block. -/
theorem stripBlock_readBlock (xs : Reads) (ops : List (List Place)) (b : List Stmt) :
    stripBlock (readBlock xs ops b) = stripBlock b := by
  match b with
  | [] => simp [readBlock]
  | s :: rest =>
    match h : dropOf s with
    | some q =>
      simp only [readBlock, h]
      rw [stripBlock_insertRead xs.dying ops s (by simp [h])]
      simp [stripBlock, stripBlock_readBlock xs ops rest]
    | none =>
      simp only [readBlock, h]
      simp [stripBlock, stripStmt_readStmt xs s, stripBlock_readBlock (xs.bind s) (stmtOps xs s) rest]
termination_by structural b
end

/-- The order that a function puts the drops of its dying parameters in
erases to the elaborated body. -/
theorem stripBlock_ordered (xs : Reads) (b : List Stmt) (c : Prop) [Decidable c] :
    stripBlock (if c then b else readBlock xs [] b) = stripBlock b := by
  split <;> simp [stripBlock_readBlock]

/-- A program and its elaboration are the same once their drops,
`withDrops`, temporaries and `%`-named declarations are erased. -/
theorem stripProgram_elabProgram (prog : Program) :
    stripProgram (elabProgram prog) = stripProgram prog := by
  have hf : ∀ fd : FunDecl, stripFun (elabFun prog fd) = stripFun fd := by
    intro fd
    cases h : fd.resultOut with
    | none => simp [stripFun, elabFun, h, stripBlock_elabBody, stripBlock_tempBlock, stripBlock_ordered]
    | some p =>
      simp [stripFun, elabFun, h, stripBlock_skipEntry, stripBlock_elabBody, stripBlock_tempBlock,
        stripBlock_ordered]
  have hs : ∀ sd : StructDecl, stripStruct (elabStruct prog sd) = stripStruct sd := by
    intro sd
    cases sd
    simp [stripStruct, elabStruct, elabDeinit, stripBlock_readBlock, stripBlock_elabBody, stripBlock_tempBlock,
      Option.map_map, Function.comp_def, hf]
  simp [stripProgram, elabProgram, Function.comp_def, hf, hs]

end MojoGrimoire.Elab
