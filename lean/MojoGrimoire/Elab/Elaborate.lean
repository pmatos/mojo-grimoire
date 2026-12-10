import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.InPlace
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Return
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
(#251). An assignment of the value of a call to an element, or through a
reference bound with `ref`, builds the value in place: the old value dies
once the call's operands are read (`buildInPlace`, #309). When the
operation at the top of an assignment's value reads the old value where it
is, not copied into a `var` parameter, it dies with the values that the
operation last uses, before the store or at it (`storeSplit`, #252).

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
with the statement's other values (#407). When a reference that the
operation returns may point into it, the statement reads that reference,
so it dies after the statement's other values, and so does a local
variable the reference may point into (#422).

`MojoGrimoire.Elab.Operations` elaborates the operations inside
expressions; this module elaborates statements, blocks and bodies.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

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

/-- The owned slots that a reference that the operation at the top of `e`,
a call or a method call, returns may point into (`locSlots`), in the order
of `owned`. A `var` declaration that copies the reference's value, and an
assignment that stores it, read the reference at the statement, so these
slots die after the statement's other values (#422). A `ref` binding and
an expression statement only locate a returned reference, and `_ = e`
discards it, so they keep no slot (#523, #250). -/
def keptSlots (ctx : Ctx) : Expr → List Place
  | e@(.call ..) | e@(.method ..) =>
    ctx.owned.filter (locSlots ctx.prog ctx.sl ctx.env e).contains
  | _ => []

/-- The statements that drop the slots `d` that die at a statement, given
the slots `kept` that a reference its operation returns keeps until the
statement reads it: the others die first, then those, both in the order of
`owned` (#407, #422). -/
def dropsAfter (ctx : Ctx) (kept d : List Place) (ifPresent : Place → Bool := fun _ => false) :
    List Stmt :=
  if kept.isEmpty then drops ctx.owned d ifPresent
  else drops ctx.owned (d.filter fun q => !kept.contains q) ifPresent ++
    drops ctx.owned (d.filter fun q => kept.contains q) ifPresent

/-- The elaboration of the assignment `p = e`, given the slots live after
it, `after`. The value `e` is evaluated after the indices of `p`, and a
slot whose last use is one of those indices dies there, before the value
(#306). The values that `e` last uses at the top of the statement die with
the statement's other values, after it, unless the old value that it
replaces dies at the top of `e` too (`storeSplit`): those that die before
it die before the new value is stored, but those that a reference that `e`
returns may point into, which the store reads, and those after it after
the store, then the new value of a whole slot that is not live after it
(#252). -/
def elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let target := if sl.isSlot p then [] else sl.of p
  let live := union (diff after (if sl.isSlot p then [p] else [])) target
  let late := match p with | .index q _ => placeTyOf ctx.prog ctx.env q == some .int | _ => false
  let (q, pending) := elabPlace { ctx with indexOwned := true } p (union after (uses sl e)) late
  let e' := elabExpr ctx true e live
  let gone := e'.dropped ++ consumedIn ctx e ++ consumedIndex ctx p ++ placeDrops q
  let out := buildInPlace ctx p e e'.out
  let dead := union (dying sl (.assign p e) gone after) pending
  let d := ctx.owned.filter (diff e'.uses (union (moves sl e) (union gone live))).contains
  let guarded := (union pending (partlyMoved ctx (.assign p e))).contains
  match (storeSplit ctx p e e'.out d).map (diff · (locSlots ctx.prog sl ctx.env e)) with
  | none => .assign q out :: dropsAfter ctx (keptSlots ctx e) dead guarded
  | some pre =>
    .assign q (beforeStore out pre) ::
      (dropsAfter ctx (keptSlots ctx e) (diff dead (p :: pre)) guarded ++
        drops ctx.owned (dead.filter (· == p)))

mutual
/-- Elaborates the statement `s`, given the slots live after it, and gives
the slots live before it (`liveStmt`) with the elaborated statements. An
`if` takes the slots live before it from its elaborated branches, and a
loop computes them once, for its body and for the block around it, so
neither walks its blocks again to find them (#304). What dies at it, given what its
expressions destroy or consume, dies right after it. The value that an
assignment to a whole slot replaces is not live after its expression,
whether or not the new one is (#191). The value that `_ = e` discards dies
after what its operation last uses, as in the compiler, so the operation
destroys those itself, as one nested in an expression does (#250). -/
def elabStmtLive (ctx : Ctx) (s : Stmt) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx kept (dying sl s inner after) (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    let yes := elabBlockLive ctx a after
    let no := elabBlockLive ctx b after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let avail := diff (diff (union c'.uses branches) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    (union (uses sl c) branches, [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])
  | .whileLoop c body =>
    let entry := liveStmt ctx.prog sl ctx.env (.whileLoop c body) after
    let head := diff entry (tempsIn c)
    let loop := elabBlockLive ctx body head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let avail := diff (diff (union head origins) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true))
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx true · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      ((init.map (keptSlots ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => here (elabAssign ctx p e after)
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
    let here := elabStmtLive ctx s tail.1
    (here.1, (if s matches .decl _ _ none then [s] else here.2) ++ tail.2)
end

/-- Elaborates the statement `s` given the slots live after it. -/
def elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) : List Stmt :=
  (elabStmtLive ctx s after).2

/-- The statements that `elabStmtLive` gives are `elabStmt`'s. -/
theorem elabStmtLive_snd (ctx : Ctx) (s : Stmt) (after : List Place) :
    (elabStmtLive ctx s after).2 = elabStmt ctx s after := rfl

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
  let block := elabBlockLive ⟨prog, sl, owned, env, params, false⟩ body sl.kept
  drops owned (diff params block.1) ++ block.2

/-- The slots of the `var` and `mut` parameters among `params` whose values
are dropped. A `mut` parameter is the caller's, which it reads once the
function returns, so it lives until then, but where an assignment replaces
it: its old value dies at its last use, as a local variable's does
(#251). -/
def ownedParams (params : List Param) : List Place := paramSlots [.owned, .mutable] params

/-- The types of the parameters `params`. -/
def paramEnv (params : List Param) : TyEnv := params.map fun prm => (prm.name, prm.ty)

/-- The slots of an `out` parameter that is the function's result and whose
value is dropped: an assignment to it, or a `return e`, replaces a value
that dies there. The `self` of an initializer is no such slot. -/
def outResult (fd : FunDecl) : List Place :=
  match fd.resultOut with
  | none => []
  | some p => paramSlots [.out] [p]

/-- A function with no `out` result has none of those slots. -/
theorem outResult_nil {fd : FunDecl} (h : fd.resultOut = none) : outResult fd = [] := by
  simp [outResult, h]

/-- The body `b` without the entry drop of the `out` result `r`: that slot
holds an uninitialized blank on entry, which is no value to destroy. -/
def skipEntry (r : Name) : List Stmt → List Stmt
  | .drop (.var x) :: rest =>
    if x == r then skipEntry r rest else .drop (.var x) :: skipEntry r rest
  | b => b

/-- Elaborates a function, a method or an initializer of the program
`prog`. An `out` parameter that is the result is the caller's value: the
function keeps it, and the value an assignment replaces dies as a `mut`
parameter's does. -/
def elabFun (prog : Program) (fd : FunDecl) : FunDecl :=
  let body := (tempBlock prog (paramEnv fd.params) 0 fd.body).1
  let slots := slotsOf none fd.params
  let out := outResult fd
  let elaborated := elabBody prog { slots with kept := slots.kept ++ out } (paramEnv fd.params)
    ((ownedParams fd.params).reverse ++ out) body
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name elaborated
      | none => elaborated }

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
