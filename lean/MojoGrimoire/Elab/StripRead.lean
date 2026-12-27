import MojoGrimoire.Elab.Program
import MojoGrimoire.Elab.StripRaisedEnds

/-!
Putting the fields of a parameter that dies field by field in the order
that each operation reads them only moves drops (`readBlock`), so it erases
to the block it starts from. Naming the temporaries of a statement only
inserts them (`tempBlock`), and marking the elements of an `Int` read late
only wraps them (`markBlock`). With these, a program and its elaboration
erase to the same program (`stripProgram_elabProgram`).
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
  | .int _ | .num _ | .bool _ | .str _ => rfl
  | .place p | .transfer p | .copy p => simp [readExpr, stripExpr, stripPlace_readPlace xs p]
  | .call _ es | .list _ es | .listInit _ es => simp [readExpr, stripExpr, stripExprs_readExprs _ es]
  | .funRef _ => rfl
  | .callValue _ c es => simp [readExpr, stripExpr, stripExpr_readExpr xs c, stripExprs_readExprs _ es]
  | .method p _ es =>
    simp [readExpr, stripExpr, stripPlace_readPlace xs p, stripExprs_readExprs _ es]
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
    have way : wayOf (readExpr xs c) = wayOf c := by cases c <;> rfl
    simp [readStmt, stripStmt, way, stripExpr_readExpr, stripBlock_readBlock xs [] a, stripBlock_readBlock xs [] b]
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

/-- The hidden variable of a temporary is one (`isTempName`). -/
theorem isTempName_tempName (k : Nat) : isTempName (tempName k) = true := by
  simp [isTempName, tempName]

/-- The declarations of hidden variables erase to nothing. -/
theorem stripBlock_tempDecls (ds : List (Nat × Ty)) : stripBlock (tempDecls ds) = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [tempDecls, List.map_cons, List.reverse_cons, stripBlock_append] at *
    simp [ih, stripBlock, stripStmt, isTempName_tempName]

/-- Erasing a temporary leaves its value. -/
theorem stripExpr_wrapTemp (prog : Program) (env : TyEnv) (o : Option Ty) (a a' : Expr)
    (acc : Temps) : stripExpr (wrapTemp prog env o a a' acc).1 = stripExpr a' := by
  unfold wrapTemp
  split
  · split <;> simp [stripExpr]
  · rfl

/-- Naming the temporaries in arguments keeps their number. -/
theorem tempArgs_length (prog : Program) (env : TyEnv) (ps : List (Option Ty)) (acc : Temps)
    (es : List Expr) (keep : Bool := false) : (tempArgs prog env ps acc es keep).1.length = es.length := by
  match es with
  | [] => simp [tempArgs]
  | a :: es =>
    simp only [tempArgs]
    split
    · simp [tempArgs_length prog env ps.tail _ es keep]
    · simp [tempArgs_length prog env ps.tail _ es keep]

/-- Naming the hidden variables of subscripts read late only inserts them. -/
theorem stripExprs_wrapLateGetters (prog : Program) (env : TyEnv) (ps : List (Option Ty)) :
    ∀ (acc : Temps) (es es' : List Expr), es.length = es'.length →
      stripExprs (wrapLateGetters prog env ps acc es es').1 = stripExprs es'
  | acc, [], [], _ => by simp [wrapLateGetters, stripExprs]
  | acc, [], _ :: _, same => by simp at same
  | acc, _ :: _, [], same => by simp at same
  | acc, a :: as, e' :: es', same => by
    simp only [wrapLateGetters]
    split
    · simp [stripExprs, stripExpr_wrapTemp,
        stripExprs_wrapLateGetters prog env ps.tail _ as es' (by simpa using same)]
    · simp [stripExprs, stripExprs_wrapLateGetters prog env ps.tail _ as es' (by simpa using same)]

mutual
/-- Naming the temporaries in an expression only inserts them. -/
theorem stripExpr_tempExpr (prog : Program) (env : TyEnv) (acc : Temps) (e : Expr) (keep : Bool := false) :
    stripExpr (tempExpr prog env acc e keep).1 = stripExpr e := by
  match e with
  | .call _ args =>
    simp [tempExpr, stripExpr, stripExprs_tempArgs, stripExprs_wrapLateGetters, tempArgs_length]
  | .list _ args | .listInit _ args =>
    simp [tempExpr, stripExpr, stripExprs_tempArgs]
  | .method p m args =>
    simp [tempExpr, stripExpr, stripExprs_tempArgs, stripExprs_wrapLateGetters, tempArgs_length,
      stripPlace_tempPlace]
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => simp [tempExpr, stripExpr, stripExpr_tempExpr]
  | .binary _ a b => simp [tempExpr, stripExpr, stripExpr_tempExpr]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [tempExpr]
  | .place p | .transfer p | .copy p => simp [tempExpr, stripExpr, stripPlace_tempPlace]
  | .callValue t c args =>
    simp [tempExpr, stripExpr, stripExpr_tempExpr, stripExprs_tempArgs, stripExprs_wrapLateGetters,
      tempArgs_length]
termination_by structural e

/-- Naming and cleaning up temporary origins preserves the indices of a place. -/
theorem stripPlace_tempPlace (prog : Program) (env : TyEnv) (acc : Temps) (p : Place) (keep : Bool := false) :
    stripPlace (tempPlace prog env acc p keep).1 = stripPlace p := by
  match p with
  | .var x => rfl
  | .field q _ | .transferred q => simp [tempPlace, stripPlace, stripPlace_tempPlace]
  | .deref _ e =>
    simp only [tempPlace]
    split <;> simp [stripPlace, stripExpr, stripExpr_tempExpr _ _ _ e keep]
  | .index q i =>
    simp [tempPlace, stripPlace, stripPlace_tempPlace, stripExpr_tempExpr]
termination_by structural p

/-- Naming the temporaries in arguments only inserts them. -/
theorem stripExprs_tempArgs (prog : Program) (env : TyEnv) (ps : List (Option Ty))
    (acc : Temps) (es : List Expr) (keep : Bool := false) :
    stripExprs (tempArgs prog env ps acc es keep).1 = stripExprs es := by
  match es with
  | [] => simp [tempArgs, stripExprs]
  | a :: es =>
    simp only [tempArgs]
    split
    · simp [stripExprs, stripExpr_tempExpr, stripExprs_tempArgs]
    · simp [stripExprs, stripExpr_wrapTemp, stripExpr_tempExpr, stripExprs_tempArgs]
termination_by structural es
end

/-- A statement after the declarations of its hidden variables erases to
the statement. -/
theorem stripBlock_withTemps (s : Stmt) (acc : Temps) :
    stripBlock (withTemps s acc).1 = stripStmt s := by
  simp [withTemps, stripBlock_append, stripBlock_tempDecls, stripBlock]

mutual
/-- Naming the temporaries of a statement only inserts them. -/
theorem stripBlock_tempStmt (prog : Program) (env : TyEnv) (k : Nat) (s : Stmt) (keep : Bool := false) :
    stripBlock (tempStmt prog env k s keep).1 = stripStmt s := by
  match s with
  | .decl _ _ (some _) | .refDecl .. | .ret (some _) =>
    simp [tempStmt, stripBlock_withTemps, stripStmt, stripExpr_tempExpr]
  | .expr _ | .discard _ =>
    simp [tempStmt, tempUnused, stripBlock_withTemps, stripStmt, stripExpr_wrapTemp, stripExpr_tempExpr]
  | .assign .. => simp [tempStmt, stripBlock_withTemps, stripStmt, stripExpr_tempExpr, stripPlace_tempPlace]
  | .print _ => simp [tempStmt, stripBlock_withTemps, stripStmt, stripExprs_tempArgs]
  | .ifElse c .. =>
    have way : wayOf (tempExpr prog env (k, []) c keep).1 = wayOf c := by cases c <;> rfl
    simp [tempStmt, way, stripBlock_append, stripBlock_tempDecls, stripBlock, stripStmt,
      stripExpr_tempExpr, stripBlock_tempBlock]
  | .whileLoop .. =>
    simp [tempStmt, stripBlock_append, stripBlock_tempDecls, stripBlock, stripStmt,
      stripExpr_tempExpr, stripBlock_tempBlock]
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => simp [tempStmt, stripBlock]

/-- Naming the temporaries of a block only inserts them. -/
theorem stripBlock_tempBlock (prog : Program) (env : TyEnv) (k : Nat) (b : List Stmt) (keep : Bool := false) :
    stripBlock (tempBlock prog env k b keep).1 = stripBlock b := by
  match b with
  | [] => simp [tempBlock, stripBlock]
  | s :: rest =>
    simp [tempBlock, stripBlock, stripBlock_append, stripBlock_tempStmt, stripBlock_tempBlock]
end

/-- The uses of hidden variables erase to nothing. -/
theorem stripBlock_useTemps (kept : List Name) : stripBlock (useTemps kept) = [] := by
  induction kept with
  | nil => rfl
  | cons x xs ih =>
    unfold useTemps at *
    cases h : isTempName x <;> simp [h, stripBlock, stripStmt, stripExpr, stripPlace, ih]

mutual
/-- The uses that calls that never return make of temporaries erase to
nothing. -/
theorem stripStmt_keepStmt (alone : Bool) (kept : List Name) (s : Stmt) :
    stripStmt (keepStmt alone kept s) = stripStmt s := by
  match s with
  | .ifElse c a b => simp [keepStmt, stripStmt, stripBlock_keepBlock]
  | .whileLoop c body =>
    simp only [keepStmt, stripStmt, stripBlock_append, stripBlock_keepBlock]
    split <;> simp [stripBlock, stripBlock_useTemps]
  | .decl .. | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ret _ | .pass | .loopExit _
    | .drop _ | .dropIfPresent _ => simp [keepStmt]

/-- So do those in a block. -/
theorem stripBlock_keepBlock (alone : Bool) (kept : List Name) (b : List Stmt) :
    stripBlock (keepBlock alone kept b) = stripBlock b := by
  match b with
  | [] => rfl
  | s :: rest => simp [keepBlock, stripBlock, stripStmt_keepStmt, stripBlock_keepBlock]
end

/-- Naming the temporaries of the body of a function only inserts them. -/
theorem stripBlock_namedTemps (prog : Program) (env : TyEnv) (b : List Stmt) :
    stripBlock (namedTemps prog env b) = stripBlock b := by
  unfold namedTemps
  split <;> simp [stripBlock_keepBlock, stripBlock_tempBlock]

mutual
/-- Marking the elements of an `Int` read late only wraps them. -/
theorem stripExpr_markExpr (prog : Program) (env : TyEnv) (late standing : Bool) (e : Expr) :
    stripExpr (markExpr prog env late standing e) = stripExpr e := by
  match e with
  | .place (.index q i) =>
    simp only [markExpr]
    split <;> simp [markLate, stripExpr, stripPlace, stripPlace_markPlace, stripExpr_markExpr]
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _)
    | .transfer _ | .copy _ => simp [markExpr, stripExpr, stripPlace_markPlace]
  | .call .. | .listInit .. => simp [markExpr, stripExpr, stripExprs_markArgs]
  | .method .. => simp [markExpr, stripExpr, stripPlace_markPlace, stripExprs_markArgs]
  | .callValue .. => simp [markExpr, stripExpr, stripExpr_markExpr, stripExprs_markArgs]
  | .binary .. | .unary .. | .withDrops .. | .temp .. => simp [markExpr, stripExpr, stripExpr_markExpr]
  | .list .. => simp only [markExpr]; split <;> simp [stripExpr, stripExprs_markArgs]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [markExpr]
termination_by structural e

/-- The same for the indices of a place. -/
theorem stripPlace_markPlace (prog : Program) (env : TyEnv) (p : Place) :
    stripPlace (markPlace prog env p) = stripPlace p := by
  match p with
  | .var _ => rfl
  | .field q _ | .transferred q => simp [markPlace, stripPlace, stripPlace_markPlace]
  | .deref _ e => simp [markPlace, stripPlace, stripExpr_markExpr]
  | .index q i => simp [markPlace, stripPlace, stripPlace_markPlace, stripExpr_markExpr]
termination_by structural p

/-- The same for operands. -/
theorem stripExprs_markArgs (prog : Program) (env : TyEnv) (ms ss : List Bool) (es : List Expr) :
    stripExprs (markArgs prog env ms ss es) = stripExprs es := by
  match es with
  | [] => simp [markArgs, stripExprs]
  | e :: es => simp [markArgs, stripExprs, stripExpr_markExpr, stripExprs_markArgs]
termination_by structural es
end

mutual
/-- Marking the elements of an `Int` read late in a statement erases to
the statement. -/
theorem stripStmt_markStmt (prog : Program) (env : TyEnv) (s : Stmt) :
    stripStmt (markStmt prog env s) = stripStmt s := by
  match s with
  | .decl _ _ (some _) | .refDecl .. | .expr _ | .discard _ | .ret (some _) =>
    simp [markStmt, markValue, stripStmt, stripExpr_markExpr]
  | .assign .. => simp [markStmt, markValue, stripStmt, stripExpr_markExpr, stripPlace_markPlace]
  | .print _ => simp [markStmt, stripStmt, stripExprs_markArgs]
  | .ifElse c .. =>
    have way : wayOf (markExpr prog env false false c) = wayOf c := by
      cases c with
      | place p => cases p <;> simp only [markExpr] <;> (repeat' split) <;> rfl
      | _ => simp only [markExpr] <;> (repeat' split) <;> rfl
    simp [markStmt, stripStmt, way, stripExpr_markExpr, stripBlock_markBlock]
  | .whileLoop .. => simp [markStmt, stripStmt, stripExpr_markExpr, stripBlock_markBlock]
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => simp [markStmt]

/-- The same for a block. -/
theorem stripBlock_markBlock (prog : Program) (env : TyEnv) (b : List Stmt) :
    stripBlock (markBlock prog env b) = stripBlock b := by
  match b with
  | [] => simp [markBlock]
  | s :: rest => simp [markBlock, stripBlock, stripStmt_markStmt, stripBlock_markBlock]
end

/-- The order that a function puts the drops of its dying parameters in
erases to the elaborated body. -/
theorem stripBlock_ordered (xs : Reads) (b : List Stmt) (c : Prop) [Decidable c] :
    stripBlock (if c then b else readBlock xs [] b) = stripBlock b := by
  split <;> simp [stripBlock_readBlock]

/-- The drop of the old value of a parameter assigned whole erases. -/
theorem stripBlock_oldWholeDrop (prog : Program) (sl : Slots) (env : TyEnv) (x : Name)
    (fs : List Name) (pre : List Stmt) :
    stripBlock (oldWholeDrop prog sl env x fs pre) = stripBlock pre := by
  unfold oldWholeDrop
  simp only
  split
  · rw [stripBlock_append, stripBlock]
    simp only [stripStmt, List.nil_append]
    rw [← stripBlock_append, List.take_append_drop]
  · simp [stripBlock, stripStmt]

/-- So do the drops of the old values of the parameters assigned whole. -/
theorem stripBlock_wholeDrops (prog : Program) (sl : Slots) (env : TyEnv)
    (dying : List (Name × List Name)) (b : List Stmt) :
    stripBlock (wholeDrops prog sl env dying b) = stripBlock b := by
  unfold wholeDrops
  induction dying generalizing b with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rw [stripBlock_append, stripBlock_oldWholeDrop, ← stripBlock_append, List.take_append_drop]
    · rfl

/-- A program and its elaboration are the same once their drops,
`withDrops`, temporaries and `%`-named declarations are erased. -/
theorem stripProgram_elabProgram (prog : Program) :
    stripProgram (elabProgram prog) = stripProgram prog := by
  have hf : ∀ (prog : Program) (fd : FunDecl) (init : Bool), stripFun (elabFun prog fd init) = stripFun fd := by
    intro prog fd init
    cases h : fd.resultOut with
    | none =>
      cases init <;>
      simp [stripFun, elabFun, h, stripBlock_skipEntry, stripBlock_withEdges, stripBlock_namedTemps,
        stripBlock_markBlock, stripBlock_ordered, stripBlock_wholeDrops]
    | some p =>
      simp [stripFun, elabFun, h, stripBlock_skipEntry, stripBlock_withEdges, stripBlock_namedTemps,
        stripBlock_markBlock, stripBlock_ordered, stripBlock_wholeDrops]
  have hm : ∀ (prog : Program) (fd : FunDecl) (init : Bool) (owner : Option Name),
      stripFun (elabMoved prog fd init owner) = stripFun fd := by
    intro prog fd init owner
    have same := congrArg FunDecl.body (hf (seenIn prog (owner.elim fd.name (methodCallee · fd.name)))
      { fd with params := fd.params.map (settledParam fd.body) } init)
    simp only [stripFun] at same
    simp [stripFun, elabMoved, stripBlock_moveBlock, same]
  have hs : ∀ (prog : Program) (sd : StructDecl), stripStruct (elabStruct prog sd) = stripStruct sd := by
    intro prog sd
    cases sd
    simp [stripStruct, elabStruct, elabDeinit, stripBlock_readBlock, stripBlock_elabBody, stripBlock_namedTemps,
      stripBlock_markBlock, Option.map_map, Function.comp_def, hm]
  simp [stripProgram, elabProgram, Function.comp_def, hm, hs]

end MojoGrimoire.Elab
