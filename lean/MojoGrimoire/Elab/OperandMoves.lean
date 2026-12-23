import MojoGrimoire.Elab.SourceDeaths

/-!
Moves at a last use, and the deaths of the sources of copies, among the
operands of an operation (#1594, rule 3 of
`tests/sweep/transfers/README.md`).

A variable given to a parameter that owns it, at its last use, moves there,
as `MojoGrimoire.Elab.LastMoves` describes. A variable of which a copy reads
a part, or a whole that does not move, last dies at that copy
(`MojoGrimoire.Elab.SourceDeaths`). Elaboration puts such a death once the
operands of the operation are read, or, when a literal or a subscript read
late follows the copy, once the operands of that one are. So the operations
are taken from the outermost inwards: each one takes the deaths that belong
to its own operands out of the later ones.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the variable `x`, of the type that `env` gives it, moves at
its last use: it is no hidden variable, and its copy is no bit copy of a
type that is not register-passable (`bitCopied`). A value that needs no
destruction is left a copy, which a move of it does nothing more than. -/
def movable (prog : Program) (env : TyEnv) (x : Name) : Bool :=
  !isTempName x && (env.lookup x).any fun t =>
    !bitCopied prog t && !trivialType (trivialStructs prog.structs) t

/-- Whether an operation with the parameters `prms` reads the variable `x`,
once its operands `args` are evaluated, only to copy it into parameters that
own it: no other operand is or refers to a part of `x`. -/
def copiedOnly (prog : Program) (env : TyEnv) (prms : List Param) (args : List Expr) (x : Name) : Bool :=
  (prms.zip args).all fun (prm, a) => match a with
    | .place (.var y) => y != x || owns prm
    | a => exprMentions x a == 0 || madeBefore prog env a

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

/-- What an operation does with the variables that die once its operands are
read: `dying` lists them, those that die in a later operand though an earlier
one is the last to read them first (`earlierDeaths`), and `settled` those
that die at a copy of their whole or a part (`settleFrom`); `gone` lists
these and those that move. -/
structure Deaths where
  dying : List Place
  settled : List Place
  gone : List Place

/-- How an operation passes its operands: the parameters `prms`, `inTurn`
those that a copy fills in its operand's turn (`LoadOrder.rank`), the
variables that it `only` copies (`copiedOnly`), and those of which it holds a
part by other means than these operands, `held`. -/
structure Passing where
  prms : List Param
  inTurn : List Param := prms
  only : Name → Bool
  held : Name → Bool := fun _ => false

/-- The variable whose value moves into the `self` of a call of the method
`m` on the receiver `q` with the arguments `es`, which destroys `dying` once
its operands are read: a variable that moves there as an argument would
that comes before `es` (`movesTo`), or the hidden variable that holds the
value of a call, which a `self` that owns it takes whole (#1599). -/
def takesReceiver (prog : Program) (env : TyEnv) (dying : List Place) (q : Place) (m : Name)
    (es : List Expr) : Option Name :=
  match q, methodSigOn prog env q m es.length with
  | .var x, some { self := some self, params, .. } =>
    if movesTo prog env (copiedOnly prog env params es) dying self es x then some x else none
  | .deref _ (.temp x _), some { self := some self, .. } =>
    if owns self && dying.contains (.var x) then some x else none
  | _, _ => none

/-- The deaths of an operation with the operands `args`, which destroys `pre`
once they are read. A death never goes before one that comes first and that
no copy settles. -/
def Passing.deaths (p : Passing) (prog : Program) (env : TyEnv) (args : List Expr) (pre : List Place) :
    Deaths :=
  let dying := earlierDeathsOf prog env args ++ pre
  let moved := movedArgs prog env p.only dying p.prms args
  let left := (settleFrom prog env p.held (dying.filter (!moved.contains ·)) p.inTurn args).2
  let settled := (dying.takeWhile (!left.contains ·)).filter (!moved.contains ·)
  { dying, settled, gone := moved ++ settled }

/-- The operands `args` of an operation with the deaths `d`: each copy into a
parameter that owns it whose source dies then is a move (`moveArgs`), and a
variable that settles dies at its copy (`settleFrom`). -/
def Passing.settle (p : Passing) (prog : Program) (env : TyEnv) (d : Deaths) (args : List Expr) :
    List Expr :=
  (settleFrom prog env p.held d.settled p.inTurn (moveArgs prog env p.only d.dying p.prms args)).1

/-- The parameters `prms` of the callee `f` that a copy fills in its
operand's turn: none of a call whose operands have turns (`operandTurns`),
such as a reflected operator, whose operands are read from the right, and only those of `copiedField` of a fieldwise initializer, whose
other fields only read their operands. -/
def paramsInTurn (prog : Program) (f : Name) (prms : List Param) : List Param :=
  if !(operandTurns f).isEmpty then []
  else if (calleeStruct prog f).any (·.init.isNone) then
    let trivial := Thunk.mk fun _ => trivialStructs prog.structs
    prms.map fun prm => if copiedField prog trivial prm.ty then prm else { prm with conv := .read }
  else prms

/-- How the operation `op` passes its operands. The elements of a literal are
owned by it, and a receiver that is a variable is only copied when `self` owns
it. -/
def passing (prog : Program) (env : TyEnv) : Expr → Passing
  | .call f args =>
    let prms := callParams prog f
    { prms, inTurn := paramsInTurn prog f prms, only := copiedOnly prog env prms args }
  | .method p m args =>
    let sig := methodSigOn prog env p m args.length
    let prms := (sig.map (·.params)).getD []
    let copied := (sig.bind (·.self)).any owns && p matches .var _
    { prms, only := fun x => (copied || placeMentions x p == 0) && copiedOnly prog env prms args x
      held := fun x => !clearOf prog env x (.place p) }
  | .callValue t c args =>
    let prms := valueParams t
    { prms, only := fun x => exprMentions x c == 0 && copiedOnly prog env prms args x
      held := fun x => !clearOf prog env x c }
  | .list t es =>
    let prms := es.map fun _ => (⟨.owned, "", t⟩ : Param)
    { prms, only := copiedOnly prog env prms es }
  | _ => { prms := [], only := fun _ => false }

mutual
/-- The expression `e`, which destroys `pre` once its operands are read, with
its last copies into owning destinations turned into moves, and each variable
that a copy reads last dying there (`Passing.settle`), and what is left of
`pre`. The variables `gone` die earlier, in an operation around `e`. The
calls that locate a reference are left as they are, but not a call whose
value a hidden variable holds (`movePlace`). An expression that is
marked with no drops keeps its mark. -/
def moveOp (prog : Program) (env : TyEnv) (gone pre : List Place) : Expr → Expr × List Place
  | .withDrops op dead early post =>
    let r := moveOp prog env gone (dead.filter (!gone.contains ·)) op
    (if dead.isEmpty then .withDrops r.1 r.2 early post else withDropsOf r.1 r.2 early post, pre)
  | .call f es =>
    let p := passing prog env (.call f es)
    let d := p.deaths prog env es pre
    (.call f (p.settle prog env d (moveOps prog env (gone ++ d.gone) es)),
      pre.filter (!d.gone.contains ·))
  | .method q m es =>
    let p := passing prog env (.method q m es)
    let d := p.deaths prog env es pre
    let taken := takesReceiver prog env d.dying q m es
    let gone' := match taken with | some x => .var x :: d.gone | none => d.gone
    (.method (movePlace prog env gone q) m (p.settle prog env d (moveOps prog env (gone ++ gone') es)),
      (taken.map takenReceiver).toList ++ pre.filter (!gone'.contains ·))
  | .callValue t c es =>
    let p := passing prog env (.callValue t c es)
    let d := p.deaths prog env es pre
    (.callValue t (moveOp prog env gone [] c).1
        (p.settle prog env d (moveOps prog env (gone ++ d.gone) es)),
      pre.filter (!d.gone.contains ·))
  | .list t es =>
    let p := passing prog env (.list t es)
    let d := p.deaths prog env es pre
    (.list t (p.settle prog env d (moveOps prog env (gone ++ d.gone) es)),
      pre.filter (!d.gone.contains ·))
  | .listInit t es => (.listInit t (moveOps prog env gone es), pre)
  | .unary op a => (.unary op (moveOp prog env gone [] a).1, pre)
  | .binary op a b => (.binary op (moveOp prog env gone [] a).1 (moveOp prog env gone [] b).1, pre)
  | .temp x a => (.temp x (moveOp prog env gone [] a).1, pre)
  | .place q => (.place (movePlace prog env gone q), pre)
  | .transfer q => (.transfer (movePlace prog env gone q), pre)
  | .copy q => (.copy (movePlace prog env gone q), pre)
  | e => (e, pre)

/-- The operands `es`, each as `moveOp` gives it. -/
def moveOps (prog : Program) (env : TyEnv) (gone : List Place) : List Expr → List Expr
  | [] => []
  | e :: es => (moveOp prog env gone [] e).1 :: moveOps prog env gone es

/-- The place `q`, with the call whose value a hidden variable at its root
holds as `moveOp` gives it (#1599). -/
def movePlace (prog : Program) (env : TyEnv) (gone : List Place) : Place → Place
  | .deref k (.temp x a) => .deref k (.temp x (moveOp prog env gone [] a).1)
  | .field q f => .field (movePlace prog env gone q) f
  | .index q i => .index (movePlace prog env gone q) i
  | .transferred q => .transferred (movePlace prog env gone q)
  | q => q
end

/-- The expression `e` with its last copies turned into moves (`moveOp`). -/
def moveExpr (prog : Program) (env : TyEnv) (e : Expr) : Expr := (moveOp prog env [] [] e).1

/-- The expressions `es`, each as `moveExpr` gives it. -/
def moveExprs (prog : Program) (env : TyEnv) (es : List Expr) : List Expr := moveOps prog env [] es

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

/-- So does settling the deaths too (`Passing.settle`). -/
theorem stripExprs_settle (p : Passing) (prog : Program) (env : TyEnv) (d : Deaths) (args : List Expr) :
    stripExprs (p.settle prog env d args) = stripExprs args := by
  simp only [Passing.settle, stripExprs_settleFrom, stripExprs_moveArgs]

mutual
/-- So does every operation (`moveOp`). -/
theorem stripExpr_moveOp (prog : Program) (env : TyEnv) (gone pre : List Place) (e : Expr) :
    stripExpr (moveOp prog env gone pre e).1 = stripExpr e := by
  match e with
  | .withDrops op dead early post =>
    simp only [moveOp]
    split <;> simp only [stripExpr, stripExpr_withDropsOf, stripExpr_moveOp prog env gone _ op]
  | .call f es => simp only [moveOp, stripExpr, stripExprs_settle, stripExprs_moveOps prog env _ es]
  | .method p m es =>
    simp only [moveOp, stripExpr, stripExprs_settle, stripExprs_moveOps prog env _ es,
      stripPlace_movePlace prog env gone p]
  | .callValue t c es =>
    simp only [moveOp, stripExpr, stripExprs_settle, stripExprs_moveOps prog env _ es,
      stripExpr_moveOp prog env gone _ c]
  | .list t es => simp only [moveOp, stripExpr, stripExprs_settle, stripExprs_moveOps prog env _ es]
  | .listInit t es => simp only [moveOp, stripExpr, stripExprs_moveOps prog env _ es]
  | .unary op a => simp only [moveOp, stripExpr, stripExpr_moveOp prog env gone _ a]
  | .binary op a b =>
    simp only [moveOp, stripExpr, stripExpr_moveOp prog env gone _ a, stripExpr_moveOp prog env gone _ b]
  | .temp x a => simp only [moveOp, stripExpr, stripExpr_moveOp prog env gone _ a]
  | .place q => simp only [moveOp, stripExpr, stripPlace_movePlace prog env gone q]
  | .transfer q => simp only [moveOp, stripExpr, stripPlace_movePlace prog env gone q]
  | .copy q => simp only [moveOp, stripExpr, stripPlace_movePlace prog env gone q]
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => simp [moveOp]

/-- So do the operands (`moveOps`). -/
theorem stripExprs_moveOps (prog : Program) (env : TyEnv) (gone : List Place) (es : List Expr) :
    stripExprs (moveOps prog env gone es) = stripExprs es := by
  match es with
  | [] => simp [moveOps]
  | e :: es =>
    simp only [moveOps, stripExprs, stripExpr_moveOp prog env gone _ e, stripExprs_moveOps prog env gone es]

/-- So does a place (`movePlace`). -/
theorem stripPlace_movePlace (prog : Program) (env : TyEnv) (gone : List Place) (q : Place) :
    stripPlace (movePlace prog env gone q) = stripPlace q := by
  match q with
  | .deref k (.temp x a) => simp only [movePlace, stripPlace, stripExpr, stripExpr_moveOp prog env gone _ a]
  | .field q f => simp only [movePlace, stripPlace, stripPlace_movePlace prog env gone q]
  | .index q i => simp only [movePlace, stripPlace, stripPlace_movePlace prog env gone q]
  | .transferred q => simp only [movePlace, stripPlace, stripPlace_movePlace prog env gone q]
  | .var _ => simp [movePlace]
  | .deref _ (.int _) | .deref _ (.num _) | .deref _ (.bool _) | .deref _ (.str _)
  | .deref _ (.place _) | .deref _ (.transfer _) | .deref _ (.copy _) | .deref _ (.call ..)
  | .deref _ (.method ..) | .deref _ (.unary ..) | .deref _ (.binary ..) | .deref _ (.list ..)
  | .deref _ (.listInit ..) | .deref _ (.withDrops ..) | .deref _ (.funRef _)
  | .deref _ (.callValue ..) => simp [movePlace]
end

/-- So does every expression (`moveExpr`). -/
theorem stripExpr_moveExpr (prog : Program) (env : TyEnv) (e : Expr) :
    stripExpr (moveExpr prog env e) = stripExpr e := stripExpr_moveOp prog env [] [] e

/-- So do the expressions of a list (`moveExprs`). -/
theorem stripExprs_moveExprs (prog : Program) (env : TyEnv) (es : List Expr) :
    stripExprs (moveExprs prog env es) = stripExprs es := stripExprs_moveOps prog env [] es

end MojoGrimoire.Elab
