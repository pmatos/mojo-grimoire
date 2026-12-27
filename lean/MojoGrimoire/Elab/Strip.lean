import MojoGrimoire.Core.Unmade
import MojoGrimoire.Elab.ElaborateTree
import MojoGrimoire.Elab.OperationTransfers
import MojoGrimoire.Elab.EraseCopy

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
  | .num x => .num x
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
declaration of a hidden variable in it erased. The copies of a cleanup for
the ways out of its body (`wayCopies`) erase to one block when they erase
to the same one, and otherwise stay as they are, so that a copy which does
something else than the others is not erased. -/
def stripStmt : Stmt → List Stmt
  | .drop _ | .dropIfPresent _ => []
  | .ifElse c a b => eraseCopy (wayOf c) (stripExpr c) (stripBlock a) (stripBlock b)
  | .whileLoop c body => [.whileLoop (stripExpr c) (stripBlock body)]
  | .pass => [.pass]
  | .loopExit k => [.loopExit k]
  | .decl x t init => if isTempName x then [] else [.decl x t (init.map stripExpr)]
  | .refDecl x e => [.refDecl x (stripExpr e)]
  | .assign p e => [.assign (stripPlace p) (stripExpr e)]
  | .expr e => [.expr (stripExpr e)]
  | .discard e => match stripExpr e with
    | .place (.var x) => if isTempName x then [] else [.discard (.place (.var x))]
    | e => [.discard e]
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

attribute [local simp] Elaborated.op Elaborated.opAt stripExpr_withDropsOf stripExpr

mutual
/-- Elaborating an expression only inserts drops. -/
theorem stripExpr_elabExpr (ctx : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    stripExpr (elabExpr ctx top e after).out = stripExpr e := by
  match e with
  | .call f args => simp [elabExpr, stripExprs_elabOps]
  | .method p m args =>
    simp [elabExpr, stripExprs_elabOps, elabPlaceSum_out, stripPlace_elabPlace]
  | .binary op a b =>
    simp only [elabExpr]
    (repeat' split) <;>
      simp [stripExpr_elabExpr, stripExpr_elabLate]
  | .unary op a => simp [elabExpr, stripExpr_elabExpr]
  | .list t es =>
    simp only [elabExpr]
    split <;> simp [stripExprs_elabOps]
  | .listInit _ es => simp [elabExpr, stripExprs_elabOps]
  | .copy p => simp [elabExpr, elabPlaceSum_out, stripPlace_elabPlace]
  | .temp x v => simp [elabExpr, stripExpr_elabExpr]
  | .callValue t c args =>
    simp [elabExpr, stripExprs_elabOps,
      stripExpr_elabExpr]
  | .withDrops w .. => simp [elabExpr, stripExpr_elabWrapped]
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .funRef _ =>
    simp [elabExpr, elabPlaceSum_out, stripPlace_elabPlace]
termination_by structural e

/-- Elaborating an operand wrapped with drops, such as an element read late,
only inserts drops. -/
theorem stripExpr_elabWrapped (ctx : Ctx) (w : Expr) (pre early post after held due : List Place) :
    stripExpr (elabWrapped ctx w pre early post after held due).out = stripExpr w := by
  match w with
  | .place (.index q i) =>
    by_cases hg : isGetter ctx.prog i <;> simp [elabWrapped, elemOut, hg, stripPlace,
      elabPlaceSum_out, stripPlace_elabPlace, stripExpr_elabExpr, stripExpr_elabLate]
  | .place (.var _) | .place (.deref ..) | .place (.field ..) | .place (.transferred _) | .int _ | .num _
    | .bool _ | .str _ | .transfer _ | .copy _ | .call .. | .method .. | .unary .. | .binary ..
    | .list .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. =>
    simp [elabWrapped, stripExpr]
termination_by structural w

/-- Elaborating operands only inserts drops. -/
theorem stripExprs_elabOps (ctx : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place))
    {order : OperandOrder} {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    stripExprs (elabOps ctx es after held copies order backs live turns).out = stripExprs es := by
  match es with
  | [] => simp [elabOps, stripExprs]
  | e :: rest =>
    simp only [elabOps]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try cases backs.headD none) <;>
      simp [stripExprs, stripExpr_elabExpr, stripExpr_elabLate, stripExprs_elabOps ctx rest]
termination_by structural es

/-- So does elaborating an operand read late. -/
theorem stripExpr_elabLate (ctx : Ctx) (e : Expr) (after held : List Place) (due : List Place) :
    stripExpr (elabLate ctx e after held due).out = stripExpr e := by
  match e with
  | .call f args => simp [elabLate, stripExprs_elabOps]
  | .list t es =>
    simp only [elabLate]
    split <;> simp [stripExprs_elabOps]
  | .temp x v => simp [elabLate, stripExpr_elabLate]
  | .withDrops w .. => simp [elabLate, stripExpr_elabWrapped]
  | .method .. | .binary .. | .unary .. | .listInit .. | .copy _ | .int _ | .num _ | .bool _
    | .str _ | .place _ | .transfer _ | .funRef _ | .callValue .. =>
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
  have last (e : Expr) (ps : List Place) : stripExpr (dyingLast e ps) = stripExpr e := by
    unfold dyingLast; split <;> simp [stripExpr]
  unfold elabReturn
  simp only
  split <;> simp only [apply_ite stripExpr] <;>
    simp [unmadeOf, movedOf, last, stripExpr, stripPlace_elabPlace, stripExpr_elabExpr]

/-- Destroying the old value an assignment replaces in place only inserts
drops. -/
theorem stripExpr_buildInPlace (ctx : Ctx) (p : Place) (e e' : Expr) :
    stripExpr (buildInPlace ctx p e e') = stripExpr e' := by
  unfold buildInPlace addPre addPost
  repeat' split
  all_goals simp [stripExpr]

/-- Destroying values before an assignment stores its value only inserts
drops. -/
theorem stripExpr_beforeStore (o : Bool) (e : Expr) (ds : List Place) :
    stripExpr (beforeStore o e ds) = stripExpr e := by
  cases ds <;> simp only [beforeStore] <;> repeat' split
  all_goals simp [stripExpr]

/-- Destroying a replaced field last only inserts a drop. -/
theorem stripExpr_dropsLast (ps : List Place) (e : Expr) : stripExpr (dropsLast ps e) = stripExpr e := by
  unfold dropsLast
  split <;> simp [stripExpr]

/-- Moving an operation's drops to its store only moves drops. -/
theorem stripExpr_clearEarly (e : Expr) : stripExpr (clearEarly e) = stripExpr e := by
  cases e <;> simp [clearEarly, stripExpr]

/-- The same, for the value an assignment stores. -/
theorem stripExpr_ite_clearEarly (c : Prop) [Decidable c] (e : Expr) :
    stripExpr (if c then e else clearEarly e) = stripExpr e := by
  split <;> simp [stripExpr_clearEarly]

/-- Finding an element again only inserts drops. -/
theorem stripPlace_writeBack (prog : Program) (rs : Expr → List Place) (own : List (List Place)) (due : List Place)
    (q : Place) : stripPlace (writeBack prog rs own due q).1 = stripPlace q := by
  have first (ps : List Place) (e : Expr) : stripExpr (dropsFirst ps e) = stripExpr e := by cases e <;> rfl
  induction own, due, q using writeBack.induct (prog := prog) (reads := rs) <;>
    simp only [writeBack] <;> (try split) <;> simp_all [stripPlace]

/-- So does the whole target. -/
theorem stripPlace_writeTarget (prog : Program) (rs : Expr → List Place) (own : List (List Place)) (due : List Place)
    (q : Place) : stripPlace (writeTarget prog rs own due q).1 = stripPlace q := by
  cases q <;> simp [writeTarget, stripPlace, stripPlace_writeBack]

/-- Elaborating an assignment only inserts drops. -/
theorem stripBlock_elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) :
    stripBlock (elabAssign ctx p e after) = stripStmt (.assign p e) := by
  simp only [elabAssign, elabAssignWith]
  split <;> simp [stripBlock, stripStmt, stripBlock_dropsAfter, stripExpr_beforeStore, stripExpr_dropsLast,
    stripExpr_buildInPlace,
    stripExpr_ite_clearEarly, stripExpr_elabExpr, stripPlace_writeTarget, stripPlace_elabPlace]

/-- What `takeWhile` keeps satisfies its test. -/
theorem takeWhile_holds {α : Type} (p : α → Bool) (x : α) : ∀ l : List α, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact takeWhile_holds p x ys h
    · simp at h

/-- A block of drops erases to nothing. -/
theorem stripBlock_of_drops : ∀ (l : List Stmt), (∀ s ∈ l, isDrop s = true) → stripBlock l = []
  | [], _ => rfl
  | s :: rest, h => by
    have hs := h s List.mem_cons_self
    have ih := stripBlock_of_drops rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases s <;> simp_all [isDrop, stripBlock, stripStmt]

/-- Sparing a `finally`'s values from a handler's drops only removes drops. -/
theorem stripStmt_spareFor (K : List Place) (s : Stmt) : stripStmt (spareFor K s) = stripStmt s := by
  unfold spareFor
  split
  · rename_i a b
    have lead : stripBlock (b.takeWhile isDrop) = [] :=
      stripBlock_of_drops _ (fun _ hx => takeWhile_holds _ _ _ hx)
    have whole : stripBlock b = stripBlock (b.dropWhile isDrop) :=
      calc stripBlock b = stripBlock (b.takeWhile isDrop ++ b.dropWhile isDrop) := by
            rw [List.takeWhile_append_dropWhile]
        _ = stripBlock (b.dropWhile isDrop) := by rw [stripBlock_append, lead, List.nil_append]
    simp only [stripStmt, stripBlock_append, whole,
      stripBlock_of_drops _ (fun _ hx => takeWhile_holds _ _ _ (List.mem_filter.mp hx).1),
      List.nil_append]
  · rfl

/-- The same, for each statement of a block. -/
theorem stripBlock_map_spareFor (K : List Place) : ∀ b : List Stmt,
    stripBlock (b.map (spareFor K)) = stripBlock b
  | [] => rfl
  | s :: rest => by simp [stripBlock, stripStmt_spareFor, stripBlock_map_spareFor K rest]

/-- The copies of a cleanup erase to one block when each of them does. -/
theorem stripBlock_wayCopies {b normal : List Stmt} (ws : List (Way × List Stmt))
    (hn : stripBlock normal = b) (h : ∀ p ∈ ws, stripBlock p.2 = b) :
    stripBlock (wayCopies ws normal) = b := by
  induction ws with
  | nil => exact hn
  | cons p rest ih =>
    have hr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    show stripBlock [.ifElse p.1.head p.2 (wayCopies rest normal)] = b
    simp [stripBlock, stripStmt, eraseCopy, hr, hp, Stmt.beqList_refl]

mutual
/-- Elaborating a statement only inserts drops. -/
theorem stripBlock_elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) :
    stripBlock (elabStmt ctx s after) = stripStmt s := by
  match s with
  | .ifElse c a b =>
    simp only [elabStmt, elabStmtLive, elabIfWith]
    split
    · have copies {ways exits live after} : stripBlock (elabCleanup ctx ways exits live
          (elabBlockLive { ctx with sl := ctx.sl.noArm c } b after)
          (elabBlockLive { ctx with sl := ctx.sl.noArm c } b)) = stripBlock b := by
        refine stripBlock_wayCopies _ (by simp [stripBlock_append, stripBlock_drops, stripBlock_elabBlockLive]) ?_
        intro p hp
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
        rcases w with _ | _ | _ | _ <;>
          simp [atWay, stripBlock_append, stripBlock_drops, stripBlock_elabBlockLive]
      simp [stripBlock, stripStmt, wayOf_elabExpr, copies,
        stripBlock_elabBlockLive, stripExpr_elabExpr, stripBlock_map_spareFor]
    · split <;> rename_i hg <;> simp [firstArm, hg, stripBlock, stripStmt, wayOf_elabExpr, stripBlock_append, stripBlock_drops,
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
