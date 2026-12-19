import MojoGrimoire.Check.Block
import MojoGrimoire.Elab.Assign
import MojoGrimoire.Elab.ReadOrder
import MojoGrimoire.Elab.Flat
import MojoGrimoire.Elab.MustCtx
import MojoGrimoire.Elab.LiveTree
import MojoGrimoire.Elab.MustWrite
import MojoGrimoire.Elab.LiveHeld
import MojoGrimoire.Elab.Mark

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
without walking its body again (#811), and each block finds what the rest
of it assigns on every path in one pass from its end (`mustStep`, #959);
`elabStmtLive` and `elabBlockLive` compute both again at each statement,
and `MojoGrimoire.Elab.ElaborateTree` proves that both give the same
statements. Both end branches and loops with `elabIfWith` and
`elabLoopWith`.
-/
namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Completes an `if` from its two recursive block traversals. Owns the
condition, held parts and ordered edge destruction. A protected body is
visited again with its handler's live slots added to `after`. For `$try`,
a remaining body-only value dies before the handler, and values kept
solely for the handler die on normal completion. Each adapter elaborates
its fixed source block with the supplied continuation. -/
def elabIfWith (ctx : Ctx) (c : Expr) (after : List Place)
    (yesBlock noBlock : List Place → List Place × List Stmt) : List Place × List Stmt :=
  let sl := ctx.sl
  let yes := yesBlock after
  let no := noBlock after
  let branches := union yes.1 no.1
  let c' := elabExpr ctx true c branches
  let held := heldBy sl (union (diff branches yes.1) (diff branches no.1)) []
  let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
    (c'.dropped ++ consumedIn ctx c)
  let live := union (uses sl c) branches
  (union live (heldBy sl (union (diff live yes.1) (diff live no.1)) []),
    if guardedHead c then
      let body := yesBlock (union no.1 after)
      let done := if c == .call "$try" [] then diff live after else []
      let onError := drops ctx.owned (diff done no.1) (fun _ => true)
      .ifElse c'.out body.2 (onError ++ no.2) :: drops ctx.owned done (fun _ => true)
    else [.ifElse c'.out
    (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
    (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])

/-- Completes a loop from its entry liveness and recursive body traversal.
Removes condition temporaries from the head, installs the loop's own exit
destinations and supplies that context and head to the adapter. A returned
Boolean reference keeps its origins until the condition is read, before
either edge releases them. The adapter elaborates the fixed source `body`. -/
def elabLoopWith (ctx : Ctx) (c : Expr) (body : List Stmt) (entry after : List Place)
    (runBody : Ctx → List Place → List Place × List Stmt) : List Place × List Stmt :=
  let sl := ctx.sl
  let head := diff entry (tempsIn c)
  let loop := runBody { ctx with sl := sl.atLoop body after head } head
  -- Read a returned Boolean reference before either loop edge releases its origins.
  let origins := locSlots ctx.prog sl ctx.env c
  let c' := elabExpr ctx false c (union origins (union loop.1 after))
  let gone := c'.dropped ++ consumedIn ctx c
  let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
  (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
    drops ctx.owned (diff avail after) (fun _ => true))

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
    here (s' :: dropsAfter ctx [kept] (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c after (fun cont => elabBlockLive ctx a cont) (fun cont => elabBlockLive ctx b cont)
  | .whileLoop c body =>
    elabLoopWith ctx c body (liveStmt ctx.prog sl ctx.env (.whileLoop c body) after) after
      (fun loopCtx head => elabBlockLive loopCtx body head)
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .loopExit k => here [.loopExit k]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map fun e => elabExpr (ctx.valueOf e) (x != "_") e after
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
its summary instead of walking its body again, so no loop body is walked
once for each loop around it (#811). A statement without a block is
elaborated by `elabStmtLive`. -/
def elabStmtTree (ctx : Ctx) (s : Stmt) (t : LiveTree) (after : List Place) : List Place × List Stmt :=
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c after
      (fun cont => let r := elabBlockTree ctx a t.kids.1 cont; (r.1, r.2.1))
      (fun cont => let r := elabBlockTree ctx b t.kids.2 cont; (r.1, r.2.1))
  | .whileLoop c body =>
    elabLoopWith ctx c body (t.sum.toList after) after
      (fun loopCtx head => let r := elabBlockTree loopCtx body t.kids.1 head; (r.1, r.2.1))
  | s => elabStmtLive ctx s after

/-- Elaborates the block `b` as `elabBlockLive` does, given the summaries
`ts` of its statements (`treeBlock`), and gives, when asked, what `b`
assigns on every path (`mustWriteBlock`). Each statement reads what the
rest of the block assigns from the rest's own result, found once from the
end of the block (`mustStep`), not by walking the rest again (#959). -/
def elabBlockTree (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt × Thunk (List Place) :=
  match b with
  | [] => (after, [], Thunk.pure ctx.mustWrite)
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockTree { ctx with sl, env } rest ts.tail after
    let must := tail.2.2.get
    let here := elabStmtTree { ctx with mustWrite := must } s (ts.headD (.leaf LiveSum.id)) tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2.1,
      Thunk.mk fun _ => mustStep ctx.sl s rest must ctx.mustWrite)
end

/-- A simple statement uses information about later writes only through
the proper parts it retains. -/
theorem flatWrites (ctx : Ctx) (s : Stmt) (t : LiveTree) (after w : List Place)
    (hs : Flat.simple s) (h : retained ctx.sl w after s = retained ctx.sl ctx.mustWrite after s) :
    elabStmtTree { ctx with mustWrite := w } s t after = elabStmtTree ctx s t after := by
  cases s with
  | ifElse | whileLoop => contradiction
  | assign p e => simp only [elabStmtTree, elabStmtLive, MustCtx.assign ctx w p e after h]
  | _ =>
    simp only [elabStmtTree, elabStmtLive, h, MustCtx.valueOf w ctx, MustCtx.expr w (ctx.valueOf _),
      MustCtx.expr w ctx, MustCtx.consumed ctx w,
      MustCtx.list ctx w, MustCtx.ret ctx w, MustCtx.printArgs ctx w, MustCtx.moved ctx w] <;> rfl

/-- The suffix pass gives exactly the ordered live slots and statements
of a straight-line block. Its full list of writes is needed only on
explicit request. -/
theorem flatBlock_eq (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place)
    (h : b.all Flat.simple) :
    elabBlockTree ctx b ts after =
      let r := Flat.run elabStmtTree bareDecl ctx b ts after
      (r.live, r.out, Thunk.mk fun _ => mustWriteBlock ctx.sl b ctx.mustWrite) := by
  induction b generalizing ctx ts with
  | nil => simp only [elabBlockTree, Flat.run, mustWriteBlock]; rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨sl, env, he⟩ : ∃ sl env, scopeAfter ctx.prog ctx.sl ctx.env s = (sl, env) :=
      ⟨_, _, rfl⟩
    have step := mustStep_eq ctx.prog ctx.sl ctx.env s rest ctx.mustWrite
    rw [he] at step
    simp only [elabBlockTree, Flat.run, he, ih _ _ h.2, Flat.run_sum]
    rw [flatWrites { ctx with mustWrite := mustWriteBlock sl rest ctx.mustWrite } s _ _ _ h.1
      (Flat.retained_eq ctx.sl sl s rest ctx.mustWrite _)]
    congr 2
    exact Thunk.ext step

/-- Use the open suffix pass for a block without branches or loops. -/
def elabFlat (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    List Place × List Stmt × Thunk (List Place) :=
  if b.all Flat.simple then
    let r := Flat.run elabStmtTree bareDecl ctx b ts after
    (r.live, r.out, Thunk.mk fun _ => mustWriteBlockJoin ctx.sl b ctx.mustWrite)
  else elabBlockTree ctx b ts after

@[csimp] theorem elabBlockTree_eq_elabFlat : elabBlockTree = elabFlat := by
  funext ctx b ts after
  unfold elabFlat
  split
  · next h => simp only [flatBlock_eq ctx b ts after h, mustWriteBlockJoin_eq]
  · rfl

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
body runs when it replaces them before any use (#396). Each loop binds its
own `break` and `continue` destinations. Every body is elaborated from
its summaries (`elabBlockTree`, #990), with the same statements as
`elabBlockLive` (`elabBody_live`). -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let ctx : Ctx := ⟨prog, sl, owned, env, paramsAndParts, false, [], false⟩
  let block := elabBlockTree ctx body (treeBlock prog sl env body) sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2.1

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

/-- Omit the blank `out` result from the entry drops. These can include
fields as well as whole parameters. Keep their order, and stop at the
body so that a later assignment still drops the value it replaces (#1193). -/
def skipEntry (r : Name) : List Stmt → List Stmt
  | .drop p :: rest =>
    if p == .var r then skipEntry r rest else .drop p :: skipEntry r rest
  | b => b

/-- Of the drops `ps` that a body starts with, only those of the result's own
slot go. The others stay, in their order. -/
theorem skipEntry_drops (r : Name) (ps : List Place) (b : List Stmt) :
    skipEntry r (ps.map .drop ++ b) =
      (ps.filter fun | .var x => x != r | _ => true).map .drop ++ skipEntry r b := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | var x => by_cases h : x = r <;> simp [skipEntry, h, ih]
    | field q f => simp [skipEntry, ih]
    | index q i => simp [skipEntry, ih]
    | transferred q => simp [skipEntry, ih]
    | deref x e => simp [skipEntry, ih]

/-- Elaborates a function, method or initializer. An `out` result is the
caller's, like a `mut` parameter. A `deinit` parameter of a method dies
field by field, each field a slot of its own, and the fields of one such
parameter that die at one operation die in the order it reads them (#842).
One assigned whole dies whole first (`wholeDrops`). -/
def elabFun (prog : Program) (fd : FunDecl) (init : Bool := false) : FunDecl :=
  let env := paramEnv fd.params
  let dying := dyingParams prog fd.params
  let parts := keptParts dying (assignedParts prog env fd.params fd.body)
  let body := (tempBlock prog env 0 (markBlock prog env fd.body)).1
  let base := slotsOf dying parts fd.params
  let slots := callSlots prog base env base body
  let body := wholeDrops prog slots env dying body
  let out := outResult fd ++ (if init then paramSlots [.out] fd.params else [])
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let returned := if init then paramSlots [.out] fd.params ++ paramParts [.out] fd.params parts else []
  let elaborated := elabBody prog { slots with kept, returned, refResult := fd.origin.isSome } env
    (ownedSlots prog fd.params ++ out) body (paramParts [.owned, .mutable, .deinit] fd.params parts)
  let ordered := if dying.isEmpty then elaborated else
    readBlock { dying := dying.map (·.1), prog, slots, env } [] elaborated
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name ordered
      | none => if init then skipEntry "self" ordered else ordered }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. A part
inside a field that the body assigns is a slot below it (#916). Fields
that die at one operation die in the order it reads them (#799). -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let env := paramEnv [self]
  let body := (tempBlock prog env 0 (markBlock prog env body)).1
  let dying := [("self", sd.fields.map (·.1))]
  let parts := keptParts dying (assignedParts prog env [self] body)
  let base := slotsOf dying parts [self]
  let slots := callSlots prog base env base body
  let elaborated := elabBody prog slots env
    ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1)) body (paramParts [.deinit] [self] parts)
  readBlock { dying := ["self"], prog, slots, env } [] elaborated

/-- Elaborates a struct: its initializer, destructor and methods. -/
def elabStruct (prog : Program) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (elabFun prog (init := true))
    deinit := sd.deinit.map (elabDeinit prog sd)
    methods := sd.methods.map (elabFun prog) }

/-- Elaborates a program. It expects a program that the checker accepts and
that holds no `drop`. -/
def elabProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map (elabStruct prog), funs := prog.funs.map (elabFun prog) }

end MojoGrimoire.Elab
