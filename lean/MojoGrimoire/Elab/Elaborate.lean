import MojoGrimoire.Elab.Assign
import MojoGrimoire.Elab.LiveTree

/-!
ASAP elaboration: making each destruction explicit.

Mojo destroys a value right after its last use, and elaboration makes each
point explicit. A value dies inside an expression, right after the
statement that last uses it, at the start of a branch or loop body that
does not use it, or before a function body runs for a parameter it never
uses. A `mut` parameter, `self` among them, is the caller's: it is live at
every exit, and only the value an assignment replaces dies early, as for a
local variable (#251). A field the body assigns is a value of its own, and
the value it replaces dies at its last use (#396). A call that builds a
value in place ends the old value once its operands are read
(`buildInPlace`, #309); an operation that reads the old value where it is
destroys it with the values it last uses (`storeSplit`, #252). A temporary
origin of a returned reference is a hidden local declared where it is made
(`tempBlock`, #80, #199). A moved value is not destroyed. A reference's
use is a use of every value it may point into; binding one is no use. The
destruction order is the compiler's: parameters, then a call's temporaries
the last made first, then locals the last declared first (#199, #407). A
slot that a reference returned by the operation at the top of a statement
may point into dies after the statement's other values, since the
statement reads the reference (#422).

`MojoGrimoire.Elab.Operations` elaborates expressions and
`MojoGrimoire.Elab.Assign` assignments; this module elaborates statements,
blocks and bodies. A body is elaborated from the summaries of its liveness
(`MojoGrimoire.Elab.LiveTree`), which give the slots live before each loop
without walking its body again (#811); `elabStmtLive` computes them with
`liveStmt`, and `MojoGrimoire.Elab.ElaborateTree` proves that both give the
same statements.
-/
namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Elaborates the statement `s`, given the slots live after it, and gives
the slots live before it (`liveStmt`) with the elaborated statements. An
`if` takes the slots live before it from its elaborated branches, and a
loop computes them once, for its body and for the block around it, so
neither walks its blocks again to find them (#304). What dies at it, given
what its expressions destroy or consume, dies right after it. The value an
assignment replaces is not live after its expression; a discarded value
dies after what its operation last uses (#191, #250), the value of the
typed discard `_: T = e` too, which declares no slot (#401). -/
def elabStmtLive (ctx : Ctx) (s : Stmt) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx kept (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    let yes := elabBlockLive ctx a after
    let no := elabBlockLive ctx b after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let held := heldBy sl (union (diff branches yes.1) (diff branches no.1)) []
    let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
      (c'.dropped ++ consumedIn ctx c)
    let live := union (uses sl c) branches
    (union live (heldBy sl (union (diff live yes.1) (diff live no.1)) []), [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])
  | .whileLoop c body =>
    let entry := liveStmt ctx.prog sl ctx.env (.whileLoop c body) after
    let head := diff entry (tempsIn c)
    let loop := elabBlockLive ctx body head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let gone := c'.dropped ++ consumedIn ctx c
    let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
    (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true))
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx (x != "_") · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      (if x == "_" then [] else (init.map (keptSlots ctx)).getD [])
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

/-- Whether the statement is a declaration without an initializer, which
elaborates to itself: its value is filled in later. -/
def bareDecl : Stmt → Bool
  | .decl _ _ none => true
  | _ => false

/-- The slots live on entry and the elaborated block. -/
def elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) : List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockLive { ctx with sl, env } rest after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtLive { ctx with mustWrite := must } s tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

mutual
/-- Elaborates the statement `s` as `elabStmtLive` does, given the summaries
`t` of its liveness (`treeStmt`): a loop reads the slots live before it from
its summary instead of walking its body again, so nested loops take time
linear in their size (#811). -/
def elabStmtTree (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx kept (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    let yes := elabBlockTree ctx a t.kids.1 after
    let no := elabBlockTree ctx b t.kids.2 after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let held := heldBy sl (union (diff branches yes.1) (diff branches no.1)) []
    let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
      (c'.dropped ++ consumedIn ctx c)
    let live := union (uses sl c) branches
    (union live (heldBy sl (union (diff live yes.1) (diff live no.1)) []), [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])
  | .whileLoop c body =>
    let entry := t.sum.toList after
    let head := diff entry (tempsIn c)
    let loop := elabBlockTree ctx body t.kids.1 head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let gone := c'.dropped ++ consumedIn ctx c
    let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
    (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true))
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx (x != "_") · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      (if x == "_" then [] else (init.map (keptSlots ctx)).getD [])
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

/-- Elaborates the block `b` as `elabBlockLive` does, given the summaries
`ts` of its statements (`treeBlock`). -/
def elabBlockTree (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockTree { ctx with sl, env } rest ts.tail after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtTree { ctx with mustWrite := must } s (ts.headD (.leaf LiveSum.id)) tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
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

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. Those parts and the assigned parts of the parameters die with
the parameters, before a call's temporaries (#453). The slots the caller
reads (`Slots.kept`) are live once it ends; the locals die after them,
the last declared first. The assigned
parts `entry` of the parameters that hold a value on entry die before the
body runs when it replaces them before any use (#396). The block is
elaborated from the summaries of its liveness (`elabBlockTree`), which
gives what `elabBlockLive` gives (`elabBody_live`). -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsUnder (splitPlace p).1
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsUnder (splitPlace p).1
  let block := elabBlockTree ⟨prog, sl, owned, env, paramsAndParts, false, []⟩ body
    (treeBlock prog sl env body) sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2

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

/-- Elaborates a function, method or initializer. An `out` result is the
caller's, like a `mut` parameter. -/
def elabFun (prog : Program) (fd : FunDecl) : FunDecl :=
  let env := paramEnv fd.params
  let parts := assignedParts prog env fd.params fd.body
  let body := (tempBlock prog env 0 fd.body).1
  let slots := slotsOf none parts fd.params
  let out := outResult fd
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let elaborated := elabBody prog { slots with kept } env
    ((ownedParams fd.params).reverse ++ out) body (paramParts [.owned, .mutable] fd.params parts)
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name elaborated
      | none => elaborated }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let body := (tempBlock prog (paramEnv [self]) 0 body).1
  elabBody prog (slotsOf (some (sd.fields.map (·.1))) [] [self]) (paramEnv [self])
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
