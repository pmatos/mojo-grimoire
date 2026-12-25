import MojoGrimoire.Check.Block
import MojoGrimoire.Elab.Assign
import MojoGrimoire.Elab.ReadOrder
import MojoGrimoire.Elab.Flat
import MojoGrimoire.Elab.MustCtx
import MojoGrimoire.Elab.LiveTreeInputs
import MojoGrimoire.Elab.MustWrite
import MojoGrimoire.Elab.LiveHeld
import MojoGrimoire.Elab.Mark
import MojoGrimoire.Elab.Arms
import MojoGrimoire.Elab.KeepTemps
import MojoGrimoire.Elab.RaisedEnds
import MojoGrimoire.Elab.TypeParameters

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
(`namedTemps`, #80, #199). A moved value is not destroyed. A reference's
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
`elabLoopWith` (`MojoGrimoire.Elab.Arms`).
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
typed discard `_: T = e` too, which declares no slot (#401). When the
operation returns a reference, what that may point into dies after the rest,
but at an expression statement, which reads no reference, all die in one
order (#1594). -/
def elabStmtLive (ctx : Ctx) (s : Stmt) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx [kept] (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => liveBlock ctx.prog (sl.yesArm c exits) ctx.env a)
      (liveBlock ctx.prog (sl.noArm c) ctx.env b)
      (fun exits cont => elabBlockLive { ctx with sl := sl.yesArm c exits } a cont)
      (fun cont => elabBlockLive { ctx with sl := sl.noArm c } b cont)
  | .whileLoop c body =>
    elabLoopWith ctx c (liveStmt ctx.prog sl ctx.env (.whileLoop c body) after) after
      (fun loopCtx head => elabBlockLive loopCtx body head)
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .loopExit k => here [.loopExit k]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map fun e => elabExpr (ctx.valueOf e) (x != "_" || returnsRef ctx.prog ctx.env e) e after
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      (if x == "_" || isPointer t then [] else (init.map (keptSlots ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx.bound true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => here (elabAssign ctx p e after)
  | .expr e =>
    let e' := elabExpr ctx (!returnsRef ctx.prog ctx.env e) e after
    rest (.expr e'.out) (e'.dropped ++ consumedIn ctx e)
  | .discard e =>
    -- What the pointers in the value point to outlives its destructor (#1822).
    let e' := elabExpr ctx (returnsRef ctx.prog ctx.env e || !(pointedBy ctx.prog ctx.sl ctx.env e).isEmpty) e after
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
    let tail := elabBlockLive { ctx with sl, env, owned := ctx.ownedAfter s } rest after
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
    elabIfWith ctx c (armsRun c) (waysOf ctx.prog c a) after
      (fun exits => (blockSum t.kids.1 (exitSummaries (ctx.sl.yesArm c exits))).toList)
      (blockSum t.kids.2 (exitSummaries (ctx.sl.noArm c))).toList
      (fun exits cont =>
        let r := elabBlockTree { ctx with sl := ctx.sl.yesArm c exits } a t.kids.1 cont; (r.1, r.2.1))
      (fun cont => let r := elabBlockTree { ctx with sl := ctx.sl.noArm c } b t.kids.2 cont; (r.1, r.2.1))
  | .whileLoop c body =>
    elabLoopWith ctx c ((t.apply (exitSummaries ctx.sl)).toList after) after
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
    let tail := elabBlockTree { ctx with sl, env, owned := ctx.ownedAfter s } rest ts.tail after
    let must := tail.2.2.get
    let here := elabStmtTree { ctx with mustWrite := must } s (ts.headD (.step .next LiveSum.id)) tail.1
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
      MustCtx.bound w ctx, MustCtx.expr w ctx.bound,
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
body runs when it replaces them before any use (#396). The value of a pending
`return` dies before them all (#1460). Each loop binds its
own `break` and `continue` destinations. Every body is elaborated from
its summaries (`elabBlockTree`, #990), with the same statements as
`elabBlockLive` (`elabBody_live`). -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := sl.result ++ orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let ctx : Ctx := ⟨prog, sl, owned, env, paramsAndParts, false, [], false, declaredAgain body, false⟩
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

/-- The slot of the value that a `return` of the function gives, while the
cleanups on its way run, when values of its type are destroyed (#1460). -/
def resultSlot (fd : FunDecl) : List Place :=
  if fd.origin.isNone && fd.resultOut.isNone && needsDrop fd.result then [.var resultName] else []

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

/-- The parameters of `fd` in the order of the text. A copy of a function for some number of arguments has
those that stand for `*xs` first (`packFirst`), where the declaration, which the program keeps, has them in
their place. -/
def writtenParams (prog : Program) (fd : FunDecl) : List Param :=
  if !fd.params.any (standsForPack ·.name) || !fd.name.contains '*' then fd.params else
    let base := (fd.name.takeWhile (· != '*')).toString
    let others (ps : List Param) := ps.filter fun p => !standsForPack p.name
    let same (d : FunDecl) := d.name == base && d.params.any (standsForPack ·.name) &&
      (others d.params).map (·.name) == (others fd.params).map (·.name) &&
      ((d.params.head?.filter (·.name == "self")).all fun self => fd.params.head? == some self)
    match (prog.funs ++ prog.structs.flatMap (·.methods)).find? same with
    | some d => packWritten (·.name) (d.params.takeWhile fun p => !standsForPack p.name).length fd.params
    | none => fd.params

/-- Elaborates a function, method or initializer. An `out` result is the
caller's, like a `mut` parameter. A `deinit` parameter of a method dies
field by field, each field a slot of its own, and the fields of one such
parameter that die at one operation die in the order it reads them (#842).
One assigned whole dies whole first (`wholeDrops`). -/
def elabFun (prog : Program) (fd : FunDecl) (init : Bool := false) : FunDecl :=
  let env := bodyEnv prog fd
  let dying := dyingParams prog fd.params
  let parts := keptParts dying (assignedParts prog env fd.params fd.body)
  let body := namedTemps prog env (markBlock prog env fd.body)
  let base := slotsOf dying parts fd.params
  let slots := callSlots prog base env base body
  let body := wholeDrops prog slots env dying body
  let out := outResult fd ++ (if init then paramSlots [.out] fd.params else [])
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let result := resultSlot fd
  let returned := result ++
    if init then paramSlots [.out] fd.params ++ paramParts [.out] fd.params parts else []
  let standing : Standing :=
    { prog, sl := slots, env, order := (ownedSlots prog fd.params ++ out).map rootOf }
  let elaborated := withEdges standing (fun body =>
    elabBody prog { slots with kept, returned, result, refResult := fd.origin.isSome }
      (env ++ [(resultName, fd.result)]) (ownedSlots prog (writtenParams prog fd) ++ out) body
      (paramParts [.owned, .mutable, .deinit] fd.params parts)) body
  let ordered := if dying.isEmpty then elaborated else
    readBlock { dying := dying.map (·.1), prog, slots, env } [] elaborated
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name ordered
      | none => if init then skipEntry "self" ordered else ordered }

end MojoGrimoire.Elab
