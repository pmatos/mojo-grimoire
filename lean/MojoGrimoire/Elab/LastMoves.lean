import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Strip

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
the value out of `x`. Only a variable itself moves, never a field, an
element or a reference. Copied more than once by one operation, `f(x, x)`,
it moves into the last destination, unless another operand reads it once
the operands are evaluated (`copiedOnly`).
The pass changes nothing that erasing the drops leaves
(`MojoGrimoire.Elab.stripBlock_moveBlock`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- How many times the variable `x` is the root of a place in `p`. -/
def placeMentions (x : Name) : Place → Nat
  | .var y => if x == y then 1 else 0
  | .field p _ | .transferred p => placeMentions x p
  | .index p i => placeMentions x p + exprMentions x i
  | .deref _ e => exprMentions x e

/-- How many times the variable `x` is the root of a place in `e`. -/
def exprMentions (x : Name) : Expr → Nat
  | .place p | .transfer p | .copy p => placeMentions x p
  | .call _ es | .list _ es | .listInit _ es => exprsMentions x es
  | .method p _ es => placeMentions x p + exprsMentions x es
  | .callValue _ c es => exprMentions x c + exprsMentions x es
  | .unary _ a | .temp _ a | .withDrops a _ _ _ => exprMentions x a
  | .binary _ a b => exprMentions x a + exprMentions x b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => 0

/-- How many times the variable `x` is the root of a place in `es`. -/
def exprsMentions (x : Name) : List Expr → Nat
  | [] => 0
  | e :: es => exprMentions x e + exprsMentions x es
end

/-- Whether the variable `x`, of the type that `env` gives it, moves at
its last use: it is no hidden variable, and its copy is no bit copy of a
type that is not register-passable (`bitCopied`). A value that needs no
destruction is left a copy, which a move of it does nothing more than. -/
def movable (prog : Program) (env : TyEnv) (x : Name) : Bool :=
  !isTempName x && (env.lookup x).any fun t =>
    !bitCopied prog t && !trivialType (trivialStructs prog.structs) t

/-- Whether the parameter `prm` owns what it is given. -/
def owns (prm : Param) : Bool := prm.conv == .owned || prm.conv == .deinit

/-- Whether the operand `e` is a value made before the operation reads the
places among its operands: a literal, an operator's result, or a call that
returns no reference and is no subscript read late. -/
def madeBefore (prog : Program) : Expr → Bool
  | .withDrops e .. => madeBefore prog e
  | .call f _ => !lateGetter prog f && (callSig prog f).toOption.any (·.origin.isNone)
  | .list .. | .binary .. | .unary .. => true
  | _ => false

/-- Whether an operation with the parameters `prms` reads the variable `x`,
once its operands `args` are evaluated, only to copy it into parameters that
own it: no other operand is or refers to a part of `x`. -/
def copiedOnly (prog : Program) (prms : List Param) (args : List Expr) (x : Name) : Bool :=
  (prms.zip args).all fun (prm, a) => match a with
    | .place (.var y) => y != x || owns prm
    | a => exprMentions x a == 0 || madeBefore prog a

/-- Whether the variable `x`, an argument of an operation that destroys
`pre` once its operands are read, given to the parameter `prm`, moves:
`prm` owns it, it dies then, the operation only copies it, as `only` says
(`copiedOnly`), and copies it into none of the later arguments `rest`, and
it is `movable`. -/
def movesTo (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) (prm : Param)
    (rest : List Expr) (x : Name) : Bool :=
  owns prm && pre.contains (.var x) && only x &&
    !rest.any (fun a => match a with | .place (.var y) => y == x | _ => false) && movable prog env x

/-- The argument `a` given to `prm`, a move when it moves there (`movesTo`). -/
def moveArg (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) (prm : Param)
    (rest : List Expr) : Expr → Expr
  | .place (.var x) => if movesTo prog env only pre prm rest x then movedOf x else .place (.var x)
  | a => a

/-- The variable that the argument `a` given to `prm` moves (`movesTo`). -/
def movedArg (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) (prm : Param)
    (rest : List Expr) : Expr → List Place
  | .place (.var x) => if movesTo prog env only pre prm rest x then [.var x] else []
  | _ => []

/-- The arguments `args` of an operation passed to `params`, each
variable that moves there turned into a move (`moveArg`). -/
def moveArgs (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) :
    List Param → List Expr → List Expr
  | prm :: prms, a :: args => moveArg prog env only pre prm args a :: moveArgs prog env only pre prms args
  | _, args => args

/-- The variables that move among the arguments `args` (`movedArg`). -/
def movedArgs (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) :
    List Param → List Expr → List Place
  | prm :: prms, a :: args => movedArg prog env only pre prm args a ++ movedArgs prog env only pre prms args
  | _, _ => []

/-- The operation `op`, which destroys `pre` once its operands are read and
`early` then `post` once it is done, with the copies into its owning
parameters whose source dies then turned into moves (`moveArgs`). The
elements of a literal are owned by it. -/
def moveOp (prog : Program) (env : TyEnv) (op : Expr) (pre early post : List Place) : Expr :=
  let rebuild (out : Expr) (moved : List Place) :=
    if moved.isEmpty then Expr.withDrops op pre early post
    else withDropsOf out (pre.filter (!moved.contains ·)) early post
  let only := copiedOnly prog
  match op with
  | .call f args =>
    let prms := callParams prog f
    rebuild (.call f (moveArgs prog env (only prms args) pre prms args))
      (movedArgs prog env (only prms args) pre prms args)
  | .method p m args =>
    let prms := ((methodSigOn prog env p m args.length).map (·.params)).getD []
    let only := fun x => placeMentions x p == 0 && only prms args x
    rebuild (.method p m (moveArgs prog env only pre prms args)) (movedArgs prog env only pre prms args)
  | .callValue t c args =>
    let prms := valueParams t
    let only := fun x => exprMentions x c == 0 && only prms args x
    rebuild (.callValue t c (moveArgs prog env only pre prms args)) (movedArgs prog env only pre prms args)
  | .list t es =>
    let prms := es.map fun _ => (⟨.owned, "", t⟩ : Param)
    rebuild (.list t (moveArgs prog env (only prms es) pre prms es))
      (movedArgs prog env (only prms es) pre prms es)
  | _ => .withDrops op pre early post

mutual
/-- The expression `e` with its last copies into owning destinations
turned into moves (`moveOp`), inner operations first. The calls that
locate a reference are left as they are. -/
def moveExpr (prog : Program) (env : TyEnv) : Expr → Expr
  | .withDrops op pre early post => moveOp prog env (moveExpr prog env op) pre early post
  | .call f es => .call f (moveExprs prog env es)
  | .method p m es => .method p m (moveExprs prog env es)
  | .callValue t c es => .callValue t (moveExpr prog env c) (moveExprs prog env es)
  | .list t es => .list t (moveExprs prog env es)
  | .listInit t es => .listInit t (moveExprs prog env es)
  | .unary op a => .unary op (moveExpr prog env a)
  | .binary op a b => .binary op (moveExpr prog env a) (moveExpr prog env b)
  | .temp x a => .temp x (moveExpr prog env a)
  | e => e

/-- The expressions `es`, each as `moveExpr` gives it. -/
def moveExprs (prog : Program) (env : TyEnv) : List Expr → List Expr
  | [] => []
  | e :: es => moveExpr prog env e :: moveExprs prog env es
end

/-- The type environment after the statement `s`: a declaration adds its
variable. -/
def bindsAfter (env : TyEnv) : Stmt → TyEnv
  | .decl x t _ => (x, t) :: env
  | _ => env

/-- The statement `s`, moved by `moveStmt`, before the rest of its block,
`rest`: a declaration or an assignment of a variable that the next
statement destroys moves the variable instead, as the operations of
`moveOp` do, and the store destroys the value it replaces, which a copy
built in its place would (`buildInPlace`). -/
def fuseMove (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) : List Stmt :=
  match s, rest with
  | .decl y t (some (.place (.var x))), .drop (.var z) :: after =>
    if x == z && movable prog env x then .decl y t (some (movedOf x)) :: after else s :: rest
  | .assign p (.place (.var x)), .drop (.var z) :: after =>
    if x == z && movable prog env x && placeMentions x p == 0 then .assign p (movedOf x) :: after
    else s :: rest
  | .assign p (.withDrops (.place (.var x)) [_] [] []), .drop (.var z) :: after =>
    if x == z && movable prog env x && placeMentions x p == 0 then .assign p (movedOf x) :: after
    else s :: rest
  | s, rest => s :: rest

mutual
/-- The statement `s` with its last copies turned into moves. -/
def moveStmt (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t init => .decl x t (init.map (moveExpr prog env))
  | .refDecl x e => .refDecl x e
  | .assign p e => .assign p (moveExpr prog env e)
  | .expr e => .expr (moveExpr prog env e)
  | .discard e => .discard (moveExpr prog env e)
  | .print args => .print (moveExprs prog env args)
  | .ifElse c a b => .ifElse (moveExpr prog env c) (moveBlock prog env a) (moveBlock prog env b)
  | .whileLoop c body => .whileLoop (moveExpr prog env c) (moveBlock prog env body)
  | .ret value => .ret (value.map (moveExpr prog env))
  | s => s

/-- The block `b`, the types of whose variables `env` gives, with its last
copies turned into moves. -/
def moveBlock (prog : Program) (env : TyEnv) : List Stmt → List Stmt
  | [] => []
  | s :: rest => fuseMove prog env (moveStmt prog env s) (moveBlock prog (bindsAfter env s) rest)
end

/-- Turning a copy into a move leaves the argument that erasing the drops
leaves. -/
theorem stripExpr_moveArg (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place)
    (prm : Param) (rest : List Expr) (a : Expr) :
    stripExpr (moveArg prog env only pre prm rest a) = stripExpr a := by
  unfold moveArg
  split
  · split <;> simp [movedOf, stripExpr]
  · rfl

/-- So do the arguments of an operation (`moveArgs`). -/
theorem stripExprs_moveArgs (prog : Program) (env : TyEnv) (only : Name → Bool) (pre : List Place) :
    ∀ (prms : List Param) (args : List Expr),
      stripExprs (moveArgs prog env only pre prms args) = stripExprs args
  | _ :: _, [] => rfl
  | [], _ => rfl
  | prm :: prms, a :: args => by
    simp [moveArgs, stripExprs, stripExpr_moveArg, stripExprs_moveArgs prog env only pre prms args]

/-- So does each operation (`moveOp`). -/
theorem stripExpr_moveOp (prog : Program) (env : TyEnv) (op : Expr) (pre early post : List Place) :
    stripExpr (moveOp prog env op pre early post) = stripExpr op := by
  unfold moveOp
  split <;> (try split) <;>
    simp only [stripExpr] <;>
    split <;> simp [stripExpr, stripExpr_withDropsOf, stripExprs_moveArgs]

mutual
/-- So does every expression (`moveExpr`). -/
theorem stripExpr_moveExpr (prog : Program) (env : TyEnv) (e : Expr) :
    stripExpr (moveExpr prog env e) = stripExpr e := by
  match e with
  | .withDrops op pre early post =>
    simp only [moveExpr, stripExpr_moveOp, stripExpr_moveExpr prog env op, stripExpr]
  | .call f es => simp only [moveExpr, stripExpr, stripExprs_moveExprs prog env es]
  | .method p m es => simp only [moveExpr, stripExpr, stripExprs_moveExprs prog env es]
  | .callValue t c es =>
    simp only [moveExpr, stripExpr, stripExpr_moveExpr prog env c, stripExprs_moveExprs prog env es]
  | .list t es => simp only [moveExpr, stripExpr, stripExprs_moveExprs prog env es]
  | .listInit t es => simp only [moveExpr, stripExpr, stripExprs_moveExprs prog env es]
  | .unary op a => simp only [moveExpr, stripExpr, stripExpr_moveExpr prog env a]
  | .binary op a b =>
    simp only [moveExpr, stripExpr, stripExpr_moveExpr prog env a, stripExpr_moveExpr prog env b]
  | .temp x a => simp only [moveExpr, stripExpr, stripExpr_moveExpr prog env a]
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .funRef _ => rfl

/-- So do the expressions of a list (`moveExprs`). -/
theorem stripExprs_moveExprs (prog : Program) (env : TyEnv) (es : List Expr) :
    stripExprs (moveExprs prog env es) = stripExprs es := by
  match es with
  | [] => rfl
  | e :: es =>
    simp only [moveExprs, stripExprs, stripExpr_moveExpr prog env e, stripExprs_moveExprs prog env es]
end

/-- Fusing a declaration or an assignment with the drop after it erases
to the two. -/
theorem stripBlock_fuseMove (prog : Program) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    stripBlock (fuseMove prog env s rest) = stripStmt s ++ stripBlock rest := by
  unfold fuseMove
  split
  · split <;> simp [stripBlock, stripStmt, movedOf, stripExpr, stripPlace]
  · split <;> simp [stripBlock, stripStmt, movedOf, stripExpr, stripPlace]
  · split <;> simp [stripBlock, stripStmt, movedOf, stripExpr, stripPlace]
  · simp [stripBlock]

mutual
/-- Turning copies into moves leaves what erasing the drops of a
statement leaves. -/
theorem stripStmt_moveStmt (prog : Program) (env : TyEnv) (s : Stmt) :
    stripStmt (moveStmt prog env s) = stripStmt s := by
  match s with
  | .decl x t init =>
    cases init <;> simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .refDecl x e => rfl
  | .assign p e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .expr e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .discard e => simp [moveStmt, stripStmt, stripExpr_moveExpr]
  | .print args => simp [moveStmt, stripStmt, stripExprs_moveExprs]
  | .ifElse c a b =>
    simp only [moveStmt, stripStmt, stripExpr_moveExpr, stripBlock_moveBlock prog env a,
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
    simp only [moveBlock, stripBlock_fuseMove, stripStmt_moveStmt prog env s,
      stripBlock_moveBlock prog (bindsAfter env s) rest, stripBlock]
end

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
`movedOf x` is `x^`, its variable dying as it moves. -/
def unmoveExpr : Expr → Expr
  | .withDrops e pre early post =>
    match (Expr.withDrops e pre early post).movedVar? with
    | some x => .transfer (.var x)
    | none => .withDrops (unmoveExpr e) pre early post
  | .place p => .place (unmovePlace p)
  | .transfer p => .transfer (unmovePlace p)
  | .copy p => .copy (unmovePlace p)
  | .call f es => .call f (unmoveExprs es)
  | .method p m es => .method (unmovePlace p) m (unmoveExprs es)
  | .callValue t c es => .callValue t (unmoveExpr c) (unmoveExprs es)
  | .list t es => .list t (unmoveExprs es)
  | .listInit t es => .listInit t (unmoveExprs es)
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

/-- The block `b`, each statement as `unmoveStmt` gives it. -/
def unmoveBlock : List Stmt → List Stmt
  | [] => []
  | s :: rest => unmoveStmt s :: unmoveBlock rest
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
