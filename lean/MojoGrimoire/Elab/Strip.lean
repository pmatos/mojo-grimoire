import MojoGrimoire.Elab.ElaborateTree
import MojoGrimoire.Elab.OperationTransfers

/-!
Elaboration only inserts drops and the hidden variables of temporaries.
`stripProgram` erases every `drop` statement, every `withDrops`, every
`temp`, and every declaration of a variable whose name starts with `%`
(`isTempName`). `stripProgram_elabProgram`
(`MojoGrimoire.Elab.StripRead`) says exactly that a program and its
elaboration erase to the same program. It says nothing about where the
inserted parts are, nor about a program that already holds some of them,
which loses them on both sides. A parsed program holds none: the parser
makes no `drop`, `withDrops` or `temp`, and no name starts with `%`, an
operator in Mojo. For such a program, elaboration changes only what the
erasure erases, and so when values are destroyed.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

mutual
/-- The place `p` with every `withDrops` in its indices erased. -/
def stripPlace : Place → Place
  | .var x => .var x
  | .field p f => .field (stripPlace p) f
  | .index p i => .index (stripPlace p) (stripExpr i)
  | .transferred p => .transferred (stripPlace p)
  | .deref x e => .deref x (stripExpr e)

/-- The expression `e` with every `withDrops` and `temp` in it erased. -/
def stripExpr : Expr → Expr
  | .int k => .int k
  | .bool b => .bool b
  | .str t => .str t
  | .place p => .place (stripPlace p)
  | .transfer p => .transfer (stripPlace p)
  | .copy p => .copy (stripPlace p)
  | .call f args => .call f (stripExprs args)
  | .method p m args => .method (stripPlace p) m (stripExprs args)
  | .unary op a => .unary op (stripExpr a)
  | .binary op a b => .binary op (stripExpr a) (stripExpr b)
  | .list t es => .list t (stripExprs es)
  | .listInit u es => .listInit u (stripExprs es)
  | .funRef f => .funRef f
  | .callValue t c args => .callValue t (stripExpr c) (stripExprs args)
  | .withDrops e _ _ _ | .temp _ e => stripExpr e

/-- The expressions `es` with every `withDrops` in them erased. -/
def stripExprs : List Expr → List Expr
  | [] => []
  | e :: es => stripExpr e :: stripExprs es
end

mutual
/-- The statement `s` with every `drop`, `withDrops`, `temp` and
declaration of a hidden variable in it erased. -/
def stripStmt : Stmt → List Stmt
  | .drop _ | .dropIfPresent _ => []
  | .ifElse c a b => [.ifElse (stripExpr c) (stripBlock a) (stripBlock b)]
  | .whileLoop c body => [.whileLoop (stripExpr c) (stripBlock body)]
  | .pass => [.pass]
  | .loopExit k => [.loopExit k]
  | .decl x t init => if isTempName x then [] else [.decl x t (init.map stripExpr)]
  | .refDecl x e => [.refDecl x (stripExpr e)]
  | .assign p e => [.assign (stripPlace p) (stripExpr e)]
  | .expr e => [.expr (stripExpr e)]
  | .discard e => [.discard (stripExpr e)]
  | .print args => [.print (stripExprs args)]
  | .ret value => [.ret (value.map stripExpr)]

/-- The block `b` with every `drop` in it erased. -/
def stripBlock : List Stmt → List Stmt
  | [] => []
  | s :: rest => stripStmt s ++ stripBlock rest
end

/-- A function with every `drop` erased from its body. -/
def stripFun (fd : FunDecl) : FunDecl := { fd with body := stripBlock fd.body }

/-- A struct with every `drop` erased from its methods. -/
def stripStruct (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map stripFun
    deinit := sd.deinit.map stripBlock
    methods := sd.methods.map stripFun }

/-- A program with every `drop` erased. -/
def stripProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map stripStruct, funs := prog.funs.map stripFun }

/-- Erasing drops distributes over the concatenation of blocks. -/
theorem stripBlock_append (a b : List Stmt) :
    stripBlock (a ++ b) = stripBlock a ++ stripBlock b := by
  induction a with
  | nil => rfl
  | cons s rest ih => simp [stripBlock, ih]

/-- A list of drops, guarded or not, erases to nothing. -/
theorem stripBlock_dropList (l : List Place) (ifPresent : Place → Bool) :
    stripBlock (l.map fun p => if ifPresent p then .dropIfPresent p else .drop p) = [] := by
  induction l with
  | nil => rfl
  | cons p rest ih => cases h : ifPresent p <;> simp [stripBlock, stripStmt, h, ih]

/-- Dropped slots erase to nothing. -/
theorem stripBlock_drops (owned d : List Place) (ifPresent : Place → Bool) :
    stripBlock (drops owned d ifPresent) = [] := by
  unfold drops
  exact stripBlock_dropList _ ifPresent

/-- The drops of groups of slots erase to nothing. -/
theorem stripBlock_dropGroups (owned : List Place) (ifPresent : Place → Bool) (kept : List (List Place))
    (d : List Place) : stripBlock (dropGroups owned ifPresent kept d) = [] := by
  induction kept generalizing d with
  | nil => exact stripBlock_drops ..
  | cons k rest ih => simp [dropGroups, stripBlock_drops, stripBlock_append, ih]

/-- The drops of a statement's values, the kept ones last, erase to
nothing. -/
theorem stripBlock_dropsAfter (ctx : Ctx) (kept : List (List Place)) (d : List Place) (ifPresent : Place → Bool) :
    stripBlock (dropsAfter ctx kept d ifPresent) = [] :=
  stripBlock_dropGroups ..

/-- Erasing the drops of an operation leaves the operation. -/
theorem stripExpr_withDropsOf (e : Expr) (pre early post : List Place) :
    stripExpr (withDropsOf e pre early post) = stripExpr e := by
  unfold withDropsOf
  split <;> simp [stripExpr]

/-- The index expression of a place only inserts drops. -/
theorem stripExpr_indexExpr (ctx : Ctx) (e : Expr) (keep : List Place) (b : Bool) (i : Expr) (due : List Place)
    (defer : Bool) : stripExpr (indexExpr ctx e keep b i due defer) = stripExpr i := by
  cases defer with
  | true =>
    simp only [indexExpr, ite_true, withDropsOf]
    split <;> simp [stripExpr]
  | false =>
    simp only [indexExpr, Bool.false_eq_true, ite_false]
    repeat' split <;> simp [withDropsOf, stripExpr]

mutual
/-- Elaborating an expression only inserts drops. -/
theorem stripExpr_elabExpr (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    stripExpr (elabExpr ctx top e after).out = stripExpr e := by
  match e with
  | .call f args => simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps]
  | .method p m args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps, elabPlaceSum_out, stripPlace_elabPlace]
  | .binary op a b =>
    simp only [elabExpr]
    (repeat' split) <;>
      simp [Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExpr_elabExpr, stripExpr_elabLate]
  | .unary op a => simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExpr_elabExpr]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps]
  | .listInit _ es => simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps]
  | .copy p => simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, elabPlaceSum_out, stripPlace_elabPlace]
  | .temp x v => simp [elabExpr, stripExpr, stripExpr_elabExpr]
  | .callValue t c args =>
    simp [elabExpr, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps,
      stripExpr_elabExpr]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .withDrops .. | .funRef _ =>
    simp [elabExpr, stripExpr, elabPlaceSum_out, stripPlace_elabPlace]
termination_by structural e

/-- Elaborating operands only inserts drops. -/
theorem stripExprs_elabOps (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place))
    {order : OperandOrder} :
    stripExprs (elabOps ctx es after held copies order).out = stripExprs es := by
  match es with
  | [] => simp [elabOps, stripExprs]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp [stripExprs, stripExpr_elabExpr, stripExpr_elabLate, stripExprs_elabOps ctx rest (afterRest order after _)]
termination_by structural es

/-- Elaborating an operand read late, a subscript or a literal, only
inserts drops. -/
theorem stripExpr_elabLate (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place) :
    stripExpr (elabLate ctx e after held due).out = stripExpr e := by
  match e with
  | .call f args => simp [elabLate, Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [Elaborated.op, Elaborated.opAt, stripExpr_withDropsOf, stripExpr, stripExprs_elabOps]
  | .temp x v => simp [elabLate, stripExpr, stripExpr_elabLate]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .bool _
    | .str _ | .place _ | .transfer _ | .withDrops .. | .funRef _ | .callValue .. =>
    simp [elabLate]
termination_by structural e

/-- Elaborating a place preserves its indices after erasure, whether it
loads its final index immediately or after an assignment's RHS. -/
theorem stripPlace_elabPlace (ctx : Ctx) (p : Place) (after : List Place) (defer : Bool) :
    stripPlace (elabPlace ctx p after defer).1 = stripPlace p := by
  match p with
  | .var _ => rfl
  | .field q f => simp [elabPlace_field, stripPlace, stripPlace_elabPlace ctx q]
  | .transferred q => simp [elabPlace_transferred, stripPlace, stripPlace_elabPlace ctx q]
  | .deref _ e => simp [elabPlace, elabPlaceSum, stripPlace, stripExpr_elabExpr _ _ e]
  | .index q e =>
    simp only [elabPlace_index]
    repeat' split
    all_goals simp [stripPlace, stripExpr_indexExpr,
      stripPlace_elabPlace, stripExpr_elabExpr]
termination_by structural p
end

/-- Elaborating the operands of `print` only inserts drops. -/
theorem stripExprs_elabPrintOps (ctx : Ctx) (args : List Expr) (atLoad : List Place)
    (es : List Expr) : stripExprs (elabPrintOps ctx args atLoad es) = stripExprs es := by
  induction es with
  | nil => simp [elabPrintOps, stripExprs]
  | cons e rest ih =>
    simp only [elabPrintOps, stripExprs]
    split <;> (try split) <;> simp [stripExpr_elabExpr, stripExpr_elabLate, ih]

/-- Elaborating the value of a `return` only inserts drops. -/
theorem stripExpr_elabReturn (ctx : Ctx) (e : Expr) :
    stripExpr (elabReturn ctx e) = stripExpr e := by
  unfold elabReturn
  split
  · simp only
    split <;> (try split) <;> simp [stripExpr, stripPlace_elabPlace]
  · split <;> simp [stripExpr, stripExpr_elabExpr]

/-- Destroying the old value an assignment replaces in place only inserts
drops. -/
theorem stripExpr_buildInPlace (ctx : Ctx) (p : Place) (e e' : Expr) :
    stripExpr (buildInPlace ctx p e e') = stripExpr e' := by
  unfold buildInPlace replacePlaces addPre
  repeat' split
  all_goals simp [stripExpr]

/-- Destroying values before an assignment stores its value only inserts
drops. -/
theorem stripExpr_beforeStore (e : Expr) (ds : List Place) :
    stripExpr (beforeStore e ds) = stripExpr e := by
  cases ds <;> simp [beforeStore, stripExpr]

/-- Elaborating an assignment only inserts drops. -/
theorem stripBlock_elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) :
    stripBlock (elabAssign ctx p e after) = stripStmt (.assign p e) := by
  simp only [elabAssign]
  split <;> simp [stripBlock, stripStmt, stripBlock_dropsAfter, stripExpr_beforeStore, stripExpr_buildInPlace,
    stripExpr_elabExpr, stripPlace_elabPlace]

mutual
/-- Elaborating a statement only inserts drops. -/
theorem stripBlock_elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) :
    stripBlock (elabStmt ctx s after) = stripStmt s := by
  match s with
  | .ifElse c a b =>
    simp only [elabStmt, elabStmtLive, elabIfWith]
    split <;> simp [stripBlock, stripStmt, stripBlock_append, stripBlock_drops,
      stripBlock_elabBlockLive, stripExpr_elabExpr]
  | .whileLoop c body =>
    simp [elabStmt, elabStmtLive, elabLoopWith, stripBlock, stripStmt, stripBlock_append, stripBlock_drops,
      stripBlock_elabBlockLive, stripExpr_elabExpr]
  | .ret value =>
    cases value <;> simp [elabStmt, elabStmtLive, stripBlock, stripStmt, stripExpr_elabReturn]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => simp [elabStmt, elabStmtLive, stripBlock, stripStmt]
  | .decl x t init =>
    cases init <;> simp [elabStmt, elabStmtLive, stripBlock, stripStmt, stripBlock_dropsAfter,
      stripExpr_elabExpr]
  | .assign p e => simp [elabStmt, elabStmtLive, stripBlock_elabAssign]
  | .refDecl .. | .expr _ | .discard _ =>
    simp [elabStmt, elabStmtLive, stripBlock, stripStmt, stripBlock_dropsAfter, stripExpr_elabExpr]
  | .print _ =>
    simp [elabStmt, elabStmtLive, elabPrintArgs, stripBlock, stripStmt, stripBlock_dropsAfter,
      stripExprs_elabPrintOps]

/-- Computing entry liveness alongside an elaborated block only inserts drops. -/
theorem stripBlock_elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) :
    stripBlock (elabBlockLive ctx b after).2 = stripBlock b := by
  match b with
  | [] => simp [elabBlockLive, stripBlock]
  | s :: rest =>
    simp only [elabBlockLive, stripBlock, stripBlock_append, stripBlock_elabBlockLive _ rest after]
    split <;> simp [stripBlock, elabStmtLive_snd, stripBlock_elabStmt]
end

/-- Elaborating a block only inserts drops. -/
theorem stripBlock_elabBlock (ctx : Ctx) (b : List Stmt) (after : List Place) :
    stripBlock (elabBlock ctx b after) = stripBlock b :=
  stripBlock_elabBlockLive ctx b after

/-- Elaborating a function body only inserts drops. -/
theorem stripBlock_elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    stripBlock (elabBody prog sl env params body entry) = stripBlock body := by
  simp [elabBody_live, stripBlock_append, stripBlock_drops, stripBlock_elabBlockLive]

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
    (es : List Expr) : (tempArgs prog env ps acc es).1.length = es.length := by
  match es with
  | [] => simp [tempArgs]
  | a :: es =>
    simp only [tempArgs]
    split
    · simp [tempArgs_length prog env ps.tail _ es]
    · simp [tempArgs_length prog env ps.tail _ es]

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
theorem stripExpr_tempExpr (prog : Program) (env : TyEnv) (acc : Temps) (e : Expr) :
    stripExpr (tempExpr prog env acc e).1 = stripExpr e := by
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
  | .int _ | .bool _ | .str _ | .funRef _ => simp [tempExpr]
  | .place p | .transfer p | .copy p => simp [tempExpr, stripExpr, stripPlace_tempPlace]
  | .callValue t c args =>
    simp [tempExpr, stripExpr, stripExpr_tempExpr, stripExprs_tempArgs, stripExprs_wrapLateGetters,
      tempArgs_length]
termination_by structural e

/-- Naming and cleaning up temporary origins preserves the indices of a place. -/
theorem stripPlace_tempPlace (prog : Program) (env : TyEnv) (acc : Temps) (p : Place) :
    stripPlace (tempPlace prog env acc p).1 = stripPlace p := by
  match p with
  | .var x => rfl
  | .field q _ | .transferred q => simp [tempPlace, stripPlace, stripPlace_tempPlace]
  | .deref _ e => simp [tempPlace, stripPlace, stripExpr_tempExpr _ _ _ e]
  | .index q i =>
    simp [tempPlace, stripPlace, stripPlace_tempPlace, stripExpr_tempExpr]
termination_by structural p

/-- Naming the temporaries in arguments only inserts them. -/
theorem stripExprs_tempArgs (prog : Program) (env : TyEnv) (ps : List (Option Ty))
    (acc : Temps) (es : List Expr) :
    stripExprs (tempArgs prog env ps acc es).1 = stripExprs es := by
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
theorem stripBlock_tempStmt (prog : Program) (env : TyEnv) (k : Nat) (s : Stmt) :
    stripBlock (tempStmt prog env k s).1 = stripStmt s := by
  match s with
  | .decl _ _ (some _) | .refDecl .. | .expr _ | .discard _ | .ret (some _) =>
    simp [tempStmt, stripBlock_withTemps, stripStmt, stripExpr_tempExpr]
  | .assign .. => simp [tempStmt, stripBlock_withTemps, stripStmt, stripExpr_tempExpr, stripPlace_tempPlace]
  | .print _ => simp [tempStmt, stripBlock_withTemps, stripStmt, stripExprs_tempArgs]
  | .ifElse .. | .whileLoop .. =>
    simp [tempStmt, stripBlock_append, stripBlock_tempDecls, stripBlock, stripStmt,
      stripExpr_tempExpr, stripBlock_tempBlock]
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => simp [tempStmt, stripBlock]

/-- Naming the temporaries of a block only inserts them. -/
theorem stripBlock_tempBlock (prog : Program) (env : TyEnv) (k : Nat) (b : List Stmt) :
    stripBlock (tempBlock prog env k b).1 = stripBlock b := by
  match b with
  | [] => simp [tempBlock, stripBlock]
  | s :: rest =>
    simp [tempBlock, stripBlock, stripBlock_append, stripBlock_tempStmt, stripBlock_tempBlock]
end

/-- Skipping the entry drop of the out result erases no statement. -/
theorem stripBlock_skipEntry (r : Name) (b : List Stmt) : stripBlock (skipEntry r b) = stripBlock b := by
  induction b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      simp only [skipEntry]
      split
      · simpa [stripBlock, stripStmt] using ih
      · simp [stripBlock, stripStmt, ih]
    | _ => rfl

end MojoGrimoire.Elab
