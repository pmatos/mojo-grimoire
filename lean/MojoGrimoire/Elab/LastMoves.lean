import MojoGrimoire.Elab.OperandMoves
import MojoGrimoire.Elab.UnreadCopies

/-!
Moves at a last use (#1594, rule 3 of `tests/sweep/transfers/README.md`).

A variable, or a `var` parameter, given to a destination that owns what
it is given, is copied, and when that copy is its last use, it dies right
after it. Mojo moves it instead: the destination takes the value, no copy
is made and the variable's destructor does not run. The exception is a
bit copy of a type that is not register-passable (`bitCopied`): Mojo
copies it and destroys the variable, as a copy whose source dies does.

Elaboration has already put that death where the copy is: in the `pre`
of the operation that makes the copy, or in a `drop` right after the
declaration or assignment that does. This pass, run once a body is
elaborated, turns each such copy into a move, `movedOf x`: the value of
`x`, with `x` dying as it is read, which the interpreter reads as taking
the value out of `x`. A field that is assigned again before it is read counts
as a variable of its own, and moves at its last use before that. Any other
field, an element or a reference never moves. Copied more than once by one operation, `f(x, x)`,
it moves into the last destination, unless another operand reads it once
the operands are evaluated (`copiedOnly`).
The pass changes nothing that erasing the drops leaves
(`MojoGrimoire.Elab.stripBlock_moveBlock`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type environment after the statement `s`: a declaration adds its
variable. -/
def bindsAfter (env : TyEnv) : Stmt → TyEnv
  | .decl x t _ => (x, t) :: env
  | _ => env

/-- The variable or field that the declaration or assignment `s` copies, and the
statement that moves it instead: one that `s` does not name otherwise. -/
def movedCopy? (s : Stmt) : Option (Place × Stmt) :=
  match s with
  | .decl y t (some (.place q)) => some (q, .decl y t (some (movedOf q)))
  | .assign p (.place q) | .assign p (.withDrops (.place q) [_] [] []) =>
    if !placeMeets q p then some (q, .assign p (movedOf q)) else none
  | _ => none

/-- The statement `s`, moved by `moveStmt`, before the rest of its block,
`rest`: a declaration or an assignment of a variable that dies right after
it moves the variable instead, as the operations of `moveOp` do, and the
store destroys the value it replaces, which a copy built in its place would
(`buildInPlace`). -/
def fuseMove (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : List Stmt :=
  match movedCopy? s with
  | some (x, moved) =>
    if movable prog env x then ((withoutDrop x rest).map (moved :: ·)).getD (s :: rest) else s :: rest
  | none => s :: rest

/-- The condition `c` of an `if` with its last copies turned into moves
(`moveExpr`), which still names the way that `c` does. -/
def moveCond (prog : Program) (env : TyEnv) (c : Expr) : Expr :=
  let c' := moveExpr prog env c
  if wayOf c' = wayOf c then c' else c

theorem wayOf_moveCond (prog : Program) (env : TyEnv) (c : Expr) : wayOf (moveCond prog env c) = wayOf c := by
  unfold moveCond; simp only; split
  · assumption
  · rfl

theorem stripExpr_moveCond (prog : Program) (env : TyEnv) (c : Expr) :
    stripExpr (moveCond prog env c) = stripExpr c := by
  unfold moveCond; simp only; split
  · exact stripExpr_moveExpr ..
  · rfl

mutual
/-- The statement `s` with its last copies turned into moves. -/
def moveStmt (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t init => .decl x t (init.map (moveExpr prog env))
  | .refDecl x e => .refDecl x (moveExpr prog env e)
  | .assign p e => .assign p (moveExpr prog env e)
  | .expr e => .expr (moveExpr prog env e)
  | .discard e => .discard (moveExpr prog env e)
  | .print args => .print (moveExprs prog env args)
  | .ifElse c a b => .ifElse (moveCond prog env c) (moveBlock prog env a) (moveBlock prog env b)
  | .whileLoop c body => .whileLoop (moveExpr prog env c) (moveBlock prog env body)
  | .ret value => .ret (value.map (moveExpr prog env))
  | s => s

/-- The block `b`, the types of whose variables `env` gives, with its last
copies turned into moves, and those that nothing reads not made
(`unmadeCopy`). -/
def moveBlock (prog : Program) (env : TyEnv) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let s' := moveStmt prog env s
    let rest' := moveBlock prog (bindsAfter env s) rest
    (unmadeCopy prog env s' rest').getD (fuseMove prog env s' rest')
end

/-- The statement that moves a variable erases to the one that copies it. -/
theorem stripStmt_movedCopy {s moved : Stmt} {x : Place} (h : movedCopy? s = some (x, moved)) :
    stripStmt moved = stripStmt s := by
  unfold movedCopy? at h
  split at h
  · cases h; simp [stripStmt, movedOf, stripExpr]
  · split at h <;> cases h; simp [stripStmt, movedOf, stripExpr]
  · split at h <;> cases h; simp [stripStmt, movedOf, stripExpr]
  · cases h

/-- Fusing a declaration or an assignment with the drop after it erases
to the two. -/
theorem stripBlock_fuseMove (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    stripBlock (fuseMove prog env s rest) = stripStmt s ++ stripBlock rest := by
  unfold fuseMove
  split
  · rename_i x moved hm
    split
    · cases h : withoutDrop x rest with
      | none => simp [stripBlock]
      | some rest' => simp [stripBlock, stripStmt_movedCopy hm, stripBlock_withoutDrop h]
    · simp [stripBlock]
  · simp [stripBlock]

mutual
/-- Turning copies into moves leaves what erasing the drops of a
statement leaves. -/
theorem stripStmt_moveStmt (prog : Program) (env : TyEnv) (s : Stmt) :
    stripStmt (moveStmt prog env s) = stripStmt s := by
  match s with
  | .decl x t init =>
    cases init <;> simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .refDecl x e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .assign p e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .expr e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .discard e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .print args => simp [moveStmt, stripStmt, stripExprs_moveExprs]
  | .ifElse c a b =>
    simp only [moveStmt, stripStmt, wayOf_moveCond, stripExpr_moveCond, stripBlock_moveBlock prog env a,
      stripBlock_moveBlock prog env b]
  | .whileLoop c body =>
    simp only [moveStmt, stripStmt, stripExpr_moveExpr, stripBlock_moveBlock prog env body]
  | .ret value => cases value <;> simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => rfl

/-- So does a block (`moveBlock`). -/
theorem stripBlock_moveBlock (prog : Program) (env : TyEnv) (b : List Stmt) :
    stripBlock (moveBlock prog env b) = stripBlock b := by
  match b with
  | [] => rfl
  | s :: rest =>
    simp only [moveBlock, stripBlock]
    rw [← stripStmt_moveStmt prog env s, ← stripBlock_moveBlock prog (bindsAfter env s) rest]
    cases h : unmadeCopy prog env (moveStmt prog env s) (moveBlock prog (bindsAfter env s) rest) with
    | none => simp [stripBlock_fuseMove]
    | some out => simp [stripBlock_unmadeCopy h]
end

/-- The variables that die at the copies among the operands `es`
(`dyingAfter`). -/
def deathsAmong (es : List Expr) : List Place :=
  es.flatMap fun e => (e.dyingAfter?.map (·.2)).getD []

/-- The variables that die at the copies among the operands of `e`. -/
def deathsWithin : Expr → List Place
  | .call _ es | .method _ _ es | .callValue _ _ es | .list _ es | .listInit _ es => deathsAmong es
  | _ => []

/-- The operation `op`, which destroys `deaths`, if there are any, once its
operands are read. -/
def dyingOnce (op : Expr) (deaths : List Place) : Expr :=
  if deaths.isEmpty then op else .withDrops op deaths [] []

/-- The operation `op`, which destroys `deaths` once its operands are read
(`dyingOnce`), with the drops around it. A wrapper without drops is a mark,
which stays outside. -/
def dropsAround (op : Expr) (deaths pre early post : List Place) : Expr :=
  match deaths, op, pre ++ early ++ post with
  | _ :: _, .withDrops op _ _ _, _ :: _ => .withDrops op (deaths ++ pre) early post
  | _, op, _ => .withDrops op pre early post

mutual
/-- The place `p` with each move in its indices read as the transfer it
is (`Expr.asTransfer`). -/
def unmovePlace : Place → Place
  | .field p f => .field (unmovePlace p) f
  | .index p i => .index (unmovePlace p) (unmoveExpr i)
  | .transferred p => .transferred (unmovePlace p)
  | .deref x e => .deref x (unmoveExpr e)
  | .var x => .var x

/-- The expression `e` with each move in it read as the transfer it is:
`movedOf p` is `p^`, its variable or field dying as it moves, and a receiver that moves
into its call is `x^` too (`takenReceiver`); a hidden variable that holds a
value and moves into the call leaves once the operands are read, and keeps the
mark that it moves. A variable that dies at
a copy among the operands of an operation dies once they are all read. -/
def unmoveExpr : Expr → Expr
  | .withDrops (.withDrops e [] [] (_ :: _)) [] [] (_ :: _) => unmoveExpr e
  | .withDrops (.withDrops (.place p) [q] [] []) [] [] [] => if p.samePath q then .transfer p else .place (unmovePlace p)
  | .withDrops (.method p m es) (.transferred q :: pre) early post =>
    if p.samePath q.taken then
      let op := dyingOnce (.method (.transferred p) m (unmoveExprs es)) (deathsAmong es)
      if (pre ++ early ++ post).isEmpty then op else dropsAround op (deathsAmong es) pre early post
    else
      let op := dyingOnce (.method (unmovePlace p) m (unmoveExprs es)) (deathsAmong es)
      dropsAround op (deathsAmong es) ((if p.heldIn q then [.transferred q] else []) ++ pre) early post
  | .withDrops e pre early post =>
    match (Expr.withDrops e pre early post).moved?, pre, early ++ post with
    | some p, _, _ => .transfer p
    | none, [p], [q] => if p.samePath q then unmoveExpr e else dropsAround (unmoveExpr e) (deathsWithin e) pre early post
    | none, _, _ => dropsAround (unmoveExpr e) (deathsWithin e) pre early post
  | .place p => .place (unmovePlace p)
  | .transfer p => .transfer (unmovePlace p)
  | .copy p => .copy (unmovePlace p)
  | .call f es => dyingOnce (.call f (unmoveExprs es)) (deathsAmong es)
  | .method p m es => dyingOnce (.method (unmovePlace p) m (unmoveExprs es)) (deathsAmong es)
  | .callValue t c es => dyingOnce (.callValue t (unmoveExpr c) (unmoveExprs es)) (deathsAmong es)
  | .list t es => dyingOnce (.list t (unmoveExprs es)) (deathsAmong es)
  | .listInit t es => dyingOnce (.listInit t (unmoveExprs es)) (deathsAmong es)
  | .unary op a => .unary op (unmoveExpr a)
  | .binary op a b => .binary op (unmoveExpr a) (unmoveExpr b)
  | .temp x a => .temp x (unmoveExpr a)
  | e@(.int _) | e@(.num _) | e@(.bool _) | e@(.str _) | e@(.funRef _) => e

/-- The expressions `es`, each as `unmoveExpr` gives it. -/
def unmoveExprs : List Expr → List Expr
  | [] => []
  | e :: es => unmoveExpr e :: unmoveExprs es
end

mutual
/-- The statement `s` with each move in it read as a transfer. -/
def unmoveStmt : Stmt → Stmt
  | .decl x t init => .decl x t (init.map unmoveExpr)
  | .refDecl x e => .refDecl x (unmoveExpr e)
  | .assign p e => .assign (unmovePlace p) (unmoveExpr e)
  | .expr e => .expr (unmoveExpr e)
  | .discard e => .discard (unmoveExpr e)
  | .print args => .print (unmoveExprs args)
  | .ifElse c a b => .ifElse (unmoveExpr c) (unmoveBlock a) (unmoveBlock b)
  | .whileLoop c body => .whileLoop (unmoveExpr c) (unmoveBlock body)
  | .ret value => .ret (value.map unmoveExpr)
  | s@.pass | s@(.loopExit _) => s
  | .drop p => .drop (unmovePlace p)
  | .dropIfPresent p => .dropIfPresent (unmovePlace p)

/-- The block `b`, each statement as `unmoveStmt` gives it. A copy that is
not made (`unmadeOf`), and the unread result of a call (`unreadOf`), are read
as made and then destroyed; the result of a `return` is destroyed by the
cleanup that it goes to. -/
def unmoveBlock : List Stmt → List Stmt
  | [] => []
  | s :: rest => unmoveStmt s :: ((s.unmade?.toList.filter (!·.1.samePath (.var resultName))).map fun (p, _) => .drop p) ++ unmoveBlock rest
end

/-- A function with each move in its body read as a transfer. -/
def unmoveFun (fd : FunDecl) : FunDecl := { fd with body := unmoveBlock fd.body }

/-- A struct with each move in its members read as a transfer. -/
def unmoveStruct (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map unmoveFun
    deinit := sd.deinit.map unmoveBlock
    methods := sd.methods.map unmoveFun }

/-- A program with each move in it read as the transfer it is, which the
checks of an explicit program read it as (`checkElaborated`). -/
def unmoveProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map unmoveStruct, funs := prog.funs.map unmoveFun }

end MojoGrimoire.Elab
