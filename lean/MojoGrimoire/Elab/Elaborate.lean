import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Temps

/-!
ASAP elaboration: making each destruction explicit.

Mojo destroys a value right after its last use. Elaboration makes those
points explicit. A control-flow edge can reach a slot before it has ever
held a value, and moving a field can leave a slot wholly empty. Their
`dropIfPresent` checks the slot before destroying it. Other last uses
require a live value. The interpreter destroys what a drop or a
`withDrops` names, and what remains when a function returns. A value is
destroyed:

- inside an expression, when an operation nested in it last uses the value:
  right after the operation reads it, for an operand passed by value, or
  right after the operation is done, for one passed by reference;
- right after the statement that last uses it otherwise, or right after the
  declaration or assignment that gives it when nothing uses it, even when
  that assignment destroys or consumes the old value, as in
  `s = s^.consume()`;
- at the start of a branch of an `if` that does not use it, when the test
  or the other branch does, and likewise at the start of a loop's body
  that does not use it, or right after the loop, when its test or the
  other path does (#272);
- at the start of a function body, for a `var` parameter the body never
  uses, or a `mut` parameter it assigns before it reads it.

A `mut` parameter, `self` among them, is the caller's, which reads it once
the function returns: it is live at every exit, so only the old value that
an assignment replaces dies, at these points, as a local variable's does
(#251). An assignment through a reference bound with `ref` of the value of
a call builds the value in place: the old value dies once the call's
operands are read (`throughRef`). When the operation at the top of an
assignment's value reads the old value where it is, not copied into a
`var` parameter, it dies with the values that the operation last uses,
before the store or at it (`storeSplit`, #252).

A temporary origin argument of a call that returns a reference, whose
value is dropped, is a local variable of its own, declared where it is made
(`MojoGrimoire.Elab.tempBlock`), so it dies as one, as the last declared:
the compiler keeps it alive until the last use of the reference (#80).
When that last use is the call in whose arguments it is made, it dies with
that call's temporaries instead, even at the top of a statement (#199).

A value moved away with `^` is not destroyed: its new owner destroys it.
Nor is one that `p^.m(…)` gives to a method that takes `var self`. A
use of a reference bound with `ref` is a use of every value it may point
into, so those values live until its last use. Binding the reference is
no use: a `ref` binding that nothing uses keeps no value alive, so the
value it merely locates dies at its previous last use. A call that returns a
reference, passed by reference to an operation, uses the values it points
into the same way, so they live until that operation is done; read by
value, it uses them until the operation's operands are read, since Mojo
reads the reference only then, and those that die then are destroyed the
last declared first. An operand of a comparison of two arrays or two
lists is passed by reference (#166, #185). The value of a `return` uses
them until it is read.
A subscript of a struct that Mojo reads late (#191) uses the places among
its getter's arguments: they live until the operands are read, when the
getter is called, and the getter destroys what it last uses right after it,
but what a reference it returns points into (`MojoGrimoire.Elab.Late`),
also under `print`, before `print` writes. On the left of `and` or `or`, it is read as a
subscript of a struct with no setter is, once, as it is evaluated: the
compiler reads it twice there, a bug (D-0011, #211).
Inside `__deinit__(deinit self)`, each field of `self` is destroyed on its own,
at the same points, so a field the body never uses is destroyed before the
body runs.

Only values of struct type, and lists and arrays of them, are dropped:
values of the other types of the core calculus have no destruction that can
be observed.
Several values destroyed at the same point are destroyed as the compiler
does: the parameters first, then what a call made, its temporaries
the last made first (#199), then the local variables, each the last
declared first; the fields of `self` in
`__deinit__` in their order, and values read by value in the order they
are read. A parameter whose last use is the operation at the top of a
statement dies once the operation is done, before its temporaries, not
with the statement's other values (#407), unless a reference that the
operation returns may point into it.

`MojoGrimoire.Elab.Operations` elaborates the operations inside
expressions; this module elaborates statements, blocks and bodies.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Elaborates the operands `es`, the last of the operands `args` of
`print`, given the slots `atLoad` live once `print` has read them, but
those of its subscripts. `print` reads its operands once every operand is
evaluated, and a place operand lives until it is done. A subscript that
Mojo reads late calls its getter then, so what the getter last uses dies
right after it, before `print` writes, and lives until then. -/
def elabPrintOps (ctx : Ctx) (args : List Expr) (atLoad : List Place) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    let late := isGetter ctx.prog e
    let before := args.take (args.length - rest.length - 1)
    let earlier := (before.map fun x => literalReads ctx x).flatten
    let later := (rest.map fun x => literalReads ctx x).flatten
    let others := union earlier later
    let live := union (union atLoad (placeUses ctx ((if late then rest else args).filter (isGetter ctx.prog))))
      others
    let held := union (union (placeUses ctx (before.filter (isGetter ctx.prog))) earlier) later
    let r := if late then (elabLate ctx e live (union held (usesList ctx.sl rest))).out
      else (elabExpr ctx false e (if wrapLiteral e then
        union atLoad (laterLoadUses ctx e rest) else union live (usesList ctx.sl rest))).out
    r :: elabPrintOps ctx args atLoad rest

/-- Elaborates the operands `args` of `print`, given the slots live after
it (`elabPrintOps`). -/
def elabPrintArgs (ctx : Ctx) (args : List Expr) (after : List Place) : List Expr :=
  elabPrintOps ctx args (union after (placeUses ctx (args.filter (!isGetter ctx.prog ·)))) args

/-- Elaborates the value `e` of a `return`. A call that returns a reference
is read once it is done, so the values it points into that the function
owns live until then, and die then in the order of `owned`. The inner
`withDrops` makes the call one operand, so that they die after it is read,
not before it is made. A subscript read late keeps only what its getter's
reference points into: its getter destroys what else it last uses. The
`mut` parameters live on, for the caller (`Slots.kept`). -/
def elabReturn (ctx : Ctx) (e : Expr) : Expr :=
  match e, diff (opKeep ctx e) ctx.sl.kept with
  | .place p, _ => .place (elabPlace ctx p ctx.sl.kept false).1
  | e, keep =>
    let e' := (elabExpr ctx false e (union keep ctx.sl.kept)).out
    if keep.isEmpty then e' else .withDrops (.withDrops e' [] [] []) keep [] []

/-- The slots that a call of the signature `sig` takes by reference, given
its arguments `args`, the receiver of a method first: those of the places
among them and of the references they return. -/
def byRefOf (ctx : Ctx) (sig : Signature) (args : List Expr) : List Place :=
  ((directArgs ctx args (sig.allParams.map (passedByValue ctx.prog))).filter (!·.2)).foldl
    (fun acc d => union acc d.1) []

/-- The operation `e`, which destroys the value in the place `p` too once
its operands are read, the last of what dies then. -/
def addPre (e : Expr) (p : Place) : Expr :=
  match e with
  | .withDrops x pre early post => .withDrops x (pre ++ [p]) early post
  | e => .withDrops e [p] [] []

/-- The places the operand `e` reads by reference, with whether it is
passed by value `m`: the place of a place operand, expanded through the
references it goes through; the places that a call or a method returning a
reference points into; a nested literal `[x]` of type `Int` like `x`. -/
def borrowOf (ctx : Ctx) (e : Expr) (m : Bool) : List Place × Bool :=
  match e with
  | .place p => (expandPlace ctx.sl p, m)
  | .list .int [x] => borrowOf ctx x true
  | .call .. | .method .. | .withDrops .. => (refPlaces ctx.prog ctx.sl ctx.env e, m)
  | _ => ([], m)

/-- The operands among `es` that are not passed by value, with the places
they read by reference, as `ms` says. -/
def borrowArgs (ctx : Ctx) : List Expr → List Bool → List (List Place × Bool)
  | [], _ => []
  | e@(.temp _ (.list .int [inner])) :: es, ms =>
    borrowOf ctx inner true :: borrowOf ctx e (ms.headD false) :: borrowArgs ctx es ms.tail
  | e :: es, ms => borrowOf ctx e (ms.headD false) :: borrowArgs ctx es ms.tail

/-- The places that a call of the signature `sig` reads by reference, given
its arguments, the receiver of a method first: those of the places among
them and of the references they return (`byRefOf`). -/
def byRefPlaces (ctx : Ctx) (sig : Signature) (args : List Expr) : List Place :=
  ((borrowArgs ctx args (sig.allParams.map (passedByValue ctx.prog))).filter (!·.2)).foldl
    (fun acc d => union acc d.1) []

/-- The places that the value `e` of an assignment reads while it builds the
new value in place, `none` when it builds none there: a call or a method
that returns a dropped value that is no reference reads its by-reference
arguments (`byRefPlaces`). -/
def buildPlaces (ctx : Ctx) (e : Expr) : Option (List Place) :=
  match refCallee ctx.prog ctx.env e with
  | some (sig, args) =>
    if sig.origin.isNone && needsDrop sig.result then some (byRefPlaces ctx sig args) else none
  | none => none

/-- The elaboration `e'` of the value `e` of an assignment to the place `p`.
When `p` is a reference bound with `ref`, and `e` calls a function, a
method or an initializer that builds a dropped value in place, the compiler
builds that value in the place that `p` points to: the value there dies
once the operands that `e` reads are read, before it runs, the last of what
dies then (#251, #444). That is so unless `e` reads by reference a place
that the reference may point into, or one that holds such a place: then the
old value dies when the new value is stored, as it does when `e` is no call
(`apartPlaces`). A copy builds nothing in place yet. -/
def throughRef (ctx : Ctx) (p : Place) (e e' : Expr) : Expr :=
  match p with
  | .var x =>
    match ctx.sl.binds.lookup x, buildPlaces ctx e with
    | some bs, some qs =>
      if qs.all fun q => bs.all (apartPlaces ctx.prog ctx.env · q) then addPre e' p else e'
    | _, _ => e'
  | _ => e'

/-- The operands among `es` that are not passed by value, as `ms` says. -/
def refOperands : List Expr → List Bool → List Expr
  | [], _ => []
  | e :: es, ms => (if ms.headD false then [] else [e]) ++ refOperands es ms.tail

/-- The operands that the operation at the top of `e` reads where they are:
those of a call or a method call that it takes by reference, the receiver
among them, and those of an operator but `and` and `or`. -/
def topOperands (ctx : Ctx) (e : Expr) : List Expr :=
  match e with
  | .call f args => refOperands args (callModes ctx.prog f)
  | .method p m args =>
    let ms := methodModes ctx.prog ctx.env p m args.length
    refOperands (.place p :: args) (ms.1 :: ms.2)
  | .binary op a b => if op == BinOp.and || op == BinOp.or then [] else [a, b]
  | .unary _ a => [a]
  | .copy p => [.place p]
  | _ => []

/-- The slots that the operation at the top of `e` reads where they are
(`topOperands`): those of its places, not of their indices, and those that
the references its other operands return point into. -/
def topDirect (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).foldl (fun acc o => union acc (match o with
    | .place q => ctx.sl.of q
    | o => locSlots ctx.prog ctx.sl ctx.env o)) []

/-- The places among the operands that the operation at the top of `e`
reads where they are (`topOperands`). -/
def topPlaces (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).filterMap fun
    | .place q => some q
    | _ => none

/-- The places that the operation at the top of the elaborated `e`
destroys once it is done. -/
def topDrops : Expr → List Place
  | .withDrops _ _ early post => early ++ post
  | _ => []

/-- The slots among `d`, those that the value `e` of an assignment to `p`
last uses at the top of the statement, in the order of `owned`, that die
before the value is stored, when the operation at the top of `e` reads
the old value that the store replaces where it is (#252); `none` when it
does not. The old value of a whole slot dies in the place of its slot in
`owned`, even when that operation destroys it once done, and a field's
in the place of its variable, first when the function does not own it,
as `self` in `__init__`; the old value of an element or of what a
reference bound with `ref` points to dies when the new value is stored,
after them all. -/
def storeSplit (ctx : Ctx) (p : Place) (e e' : Expr) (d : List Place) : Option (List Place) :=
  let before (x : Place) :=
    if ctx.owned.contains x then d.filter (ctx.owned.takeWhile (· != x)).contains else []
  if ctx.sl.isSlot p then
    if !(topPlaces ctx e).any (overlaps p) then none
    else if d.contains p then some (before p)
    else if (topDrops e').contains p then some d
    else none
  else if (ctx.sl.aliases.lookup (splitPlace p).1).isNone && !splitPlace.indexed p then
    match ctx.sl.of p with
    | [h] => if (topPlaces ctx e).any (overlaps p) then some (before h) else none
    | _ => none
  else if (ctx.sl.of p).any (topDirect ctx e).contains then some d
  else none

/-- The value `e` of an assignment, which destroys the places `ds` once it
is read, before it is stored. -/
def beforeStore (e : Expr) : List Place → Expr
  | [] => e
  | ds => .withDrops (.withDrops e [] [] []) ds [] []

/-- The elaboration of the assignment `p = e`, given the slots live after
it, `after`. The values that `e` last uses at the top of the statement die
with the statement's other values, after it, unless the old value that it
replaces dies at the top of `e` too (`storeSplit`): those that die before
it die before the new value is stored, but those that a reference that `e`
returns may point into, which the store reads, and those after it after
the store, then the new value of a whole slot that is not live after it
(#252). -/
def elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let target := if sl.isSlot p then indexUses sl p else union (sl.of p) (indexUses sl p)
  let live := union (diff after (if sl.isSlot p then [p] else [])) target
  let late := match p with | .index q _ => placeTyOf ctx.prog ctx.env q == some .int | _ => false
  let (q, pending) := elabPlace ctx p (union after (uses sl e)) late
  let e' := elabExpr ctx true e live
  let gone := e'.dropped ++ consumedIn ctx e ++ consumedIndex ctx p
  let out := throughRef ctx p e e'.out
  let dead := union (dying sl (.assign p e) gone after) pending
  let d := ctx.owned.filter (diff e'.uses (union (moves sl e) (union gone live))).contains
  let guarded := (union pending (partlyMoved ctx (.assign p e))).contains
  match (storeSplit ctx p e e'.out d).map (diff · (locSlots ctx.prog sl ctx.env e)) with
  | none => .assign q out :: drops ctx.owned dead guarded
  | some pre =>
    .assign q (beforeStore out pre) ::
      (drops ctx.owned (diff dead (p :: pre)) guarded ++ drops ctx.owned (dead.filter (· == p)))

mutual
/-- Elaborates the statement `s`, given the slots live after it. What dies at
it, given what its expressions destroy or consume, dies right after it. The
value that an assignment to a whole slot replaces is not live after its
expression, whether or not the new one is (#191). The value that `_ = e`
discards dies after what its operation last uses, as in the compiler, so
the operation destroys those itself, as one nested in an expression does
(#250). -/
def elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let rest (s' : Stmt) (inner : List Place) : List Stmt :=
    s' :: drops ctx.owned (dying sl s inner after) (partlyMoved ctx s).contains
  match s with
  | .ifElse c a b =>
    let yes := elabBlockLive ctx a after
    let no := elabBlockLive ctx b after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let avail := diff (diff (union c'.uses branches) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)]
  | .whileLoop c body =>
    let head := diff (liveStmt ctx.prog sl ctx.env (.whileLoop c body) after) (tempsIn c)
    let loop := elabBlockLive ctx body head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let avail := diff (diff (union head origins) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true)
  | .ret value => [.ret (value.map (elabReturn ctx))]
  | .pass => [.pass]
  | .drop p => [.drop p]
  | .dropIfPresent p => [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx true · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => elabAssign ctx p e after
  | .expr e =>
    let e' := elabExpr ctx true e after
    rest (.expr e'.out) (e'.dropped ++ consumedIn ctx e)
  | .discard e =>
    let e' := elabExpr ctx false e after
    rest (.discard e'.out) (e'.dropped ++ consumedIn ctx e)
  | .print args =>
    let args' := elabPrintArgs ctx args after
    rest (.print args') (droppedList args' ++ consumedList ctx args)

/-- The slots live on entry and the elaborated block. Lexical scope flows
into the suffix; its entry liveness flows back to the current statement. -/
def elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) : List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockLive { ctx with sl, env } rest after
    let out := if s matches .decl _ _ none then [s] else elabStmt ctx s tail.1
    (liveStmt ctx.prog ctx.sl ctx.env s tail.1, out ++ tail.2)
end

/-- Elaborates the block `b` given the slots live after it. -/
def elabBlock (ctx : Ctx) (b : List Stmt) (after : List Place) : List Stmt :=
  (elabBlockLive ctx b after).2

/-- Elaborates a function body. `params` is the slots the function owns on
entry, in the order they die when several die at once; those the body never
uses before it defines them are dropped before it runs. The slots that the
caller reads (`Slots.kept`) are live once it ends. The local variables die after them, the
last declared first. -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) : List Stmt :=
  let owned := union params (declaredBlock body).reverse
  let block := elabBlockLive ⟨prog, sl, owned, env, params⟩ body sl.kept
  drops owned (diff params block.1) ++ block.2

/-- The slots of the `var` and `mut` parameters among `params` whose values
are dropped. A `mut` parameter is the caller's, which it reads once the
function returns, so it lives until then, but where an assignment replaces
it: its old value dies at its last use, as a local variable's does
(#251). -/
def ownedParams (params : List Param) : List Place := paramSlots [.owned, .mutable] params

/-- The types of the parameters `params`. -/
def paramEnv (params : List Param) : TyEnv := params.map fun prm => (prm.name, prm.ty)

/-- Elaborates a function, a method or an initializer of the program
`prog`. -/
def elabFun (prog : Program) (fd : FunDecl) : FunDecl :=
  let body := (tempBlock prog (paramEnv fd.params) 0 fd.body).1
  { fd with
    body := elabBody prog (slotsOf none fd.params) (paramEnv fd.params)
      (ownedParams fd.params).reverse body }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let body := (tempBlock prog (paramEnv [self]) 0 body).1
  elabBody prog (slotsOf (some (sd.fields.map (·.1))) [self]) (paramEnv [self])
    ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1)) body

/-- Elaborates a struct: its initializer, destructor and methods. -/
def elabStruct (prog : Program) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (elabFun prog)
    deinit := sd.deinit.map (elabDeinit prog sd)
    methods := sd.methods.map (elabFun prog) }

/-- Elaborates a program. It expects a program that the checker accepts and
that holds no `drop`. -/
def elabProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map (elabStruct prog), funs := prog.funs.map (elabFun prog) }

end MojoGrimoire.Elab
