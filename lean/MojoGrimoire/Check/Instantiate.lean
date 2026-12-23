import MojoGrimoire.Check.Program
import MojoGrimoire.Check.FirstError
import MojoGrimoire.Elab.Program
import MojoGrimoire.Check.SplitParts
import MojoGrimoire.Check.Abandoned
import MojoGrimoire.Check.ReachedBodies
import MojoGrimoire.Check.Inlining

/-!
The instantiation phase, and the checking of whole programs in the
compiler's three tiers (#96 part 7, ADR-2026-11-21-1941).

The compiler instantiates the functions from `main`, after its pass
manager has checked every body, and reports the first that fails: a
literal of `Int`s of the wrong length, or a constant index out of an
array's or an `Int`'s range, in a body, in the order of the body, and
then each of its calls, the last first, depth first. A negative constant
index of a list fails as a call does, and the destructor of a value is
called where the value is destroyed, the one that the struct declares or
else the one that the compiler synthesizes for its fields, and a list's
or an array's calls its elements': the elaborated body's `drop`
statements show where (`MojoGrimoire.Elab.elabProgram`), which the
model keeps among the body's own statements, with a value that an
expression destroys destroyed after its statement (`withDropStmt`).
Unnamed results and borrowed temporaries have no
explicit drop, so the instantiation pass records their destructors too.
Only the bodies reached from `main` are instantiated, each once. Constant
conditions and transfers of control can leave parts of these bodies
uninstantiated too (#264). The order from `main` is the compiler's at `-O3`, the
default. Where its order at `-O0` differs, the order is left undefined
(#324, #331): the model keeps `-O3`'s in a body and in the arguments of
`range`, where it reports a constant index into an array before a literal
of `Int`s of the wrong length whichever is written first
(`MojoGrimoire.Check.Fit`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The places that the `withDrops` in the simple statement `s` destroy. -/
def stmtDrops : Stmt → List Place
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) => exprDrops e
  | .assign p e => placeDrops p ++ exprDrops e
  | .print args => exprsDrops args
  | _ => []

/-- The `drop` statements of the places `ps` but the hidden variables of
temporaries and the elements: an element that an operation builds a value
in place replaces is destroyed as that operation runs, and its place is no
`drop` a statement may name (#309); nor is the pending result of a
`return`, which only a cleanup names (`resultName`). -/
def keptDrops (ps : List Place) : List Stmt :=
  (ps.filter fun p =>
    !isTempName (splitPlace p).1 && !splitPlace.indexed p && p != .var resultName).map .drop

/-- A simple statement and the drops of its expression form a single
instantiation site. The drops of a return value's operands still count
when the return cuts off the rest of the block. -/
def withDropStmt : Stmt → List Stmt
  | .drop p => keptDrops [p]
  | .dropIfPresent p => if isTempName (splitPlace p).1 then [] else [.dropIfPresent p]
  | s => stripStmt s ++ keptDrops (stmtDrops s)

/-- The destructors that the compiler synthesizes, `S.__del__`, for each
struct `S` that declares no `__deinit__`: each destroys the fields, which
calls their destructors (`destructorOf`). -/
def synthesizedDestructors (prog : Program) :
    List (Name × Thunk (Except CheckError (List InstEvent))) :=
  prog.structs.filterMap fun sd =>
    if sd.deinit.isSome then none
    else some (methodCallee sd.name "__del__", Thunk.mk fun _ =>
      pure (sd.fields.filterMap fun (_, t) => (destructorOf prog t).map .call).reverse)

/-- Instantiates the body `w` and, depth first, the bodies it calls, the
last call first, unless `visited` holds it, given `bodies`, each with its
check in the instantiation phase; `fuel` bounds the depth. It gives the
bodies visited, or the first error found, located at its body. -/
def instantiate (bodies : List (Name × Thunk (Except CheckError (List InstEvent)))) :
    Nat → Name → List Name → Except Rejection (List Name)
  | 0, _, visited => pure visited
  | n + 1, w, visited => do
    if visited.contains w then return visited
    let some (_, check) := bodies.find? (·.1 == w) | return visited
    let events ← check.get.mapError (⟨w, ·⟩)
    let mut seen := w :: visited
    for e in events do
      match e with
      | .fail err => throw ⟨w, err⟩
      | .call c => seen ← instantiate bodies n c seen
    pure seen

/-- The bodies of the program `prog` written in its source, each with where
it is, in the order in which `checkTypes` checks them: the free functions
in the order of their declarations, then each struct's members. -/
def sourceBodies (prog : Program) : List (Name × FunDecl) :=
  let funs := prog.declOrder.flatMap fun
    | .func i => (prog.funs[i]?.map fun fd => (fd.name, fd)).toList
    | .struct _ _ => []
  funs ++ prog.declOrder.flatMap fun
    | .func _ => []
    | .struct i ms => match prog.structs[i]? with
      | some sd => ms.filterMap fun
        | .init => sd.init.map (sd.name ++ ".__init__", ·)
        | .deinit => sd.deinit.map fun body =>
          (sd.name ++ ".__deinit__", deinitDecl sd.name body)
        | .method j => sd.methods[j]?.map fun fd => (sd.name ++ "." ++ fd.name, fd)
        | .field _ => none
      | none => []

/-- Records the destruction of an unnamed result, such as a discarded
constructor call or a temporary argument borrowed by a call. Locating
a place or a reference result does not create a temporary. -/
def instTemporary (prog : Program) (e : Expr) : CheckM Unit := do
  if e matches .place _ then return
  if ← returnsRef prog e then return
  let result ← match e with
    | .callValue (.fn _ r _) .. => pure (some r)
    | _ => operandTy prog e
  if let some d := result.bind (destructorOf prog) then
    instRecord (.call d)

/-- The wrapper of a function converted from a read parameter to a
`var` one destroys that argument after the call (#418). Its declaration
still borrows the value. Only a function name can make this conversion. -/
def instConversion (prog : Program) (target : Ty) (e : Expr) : CheckM Unit := do
  let .funRef f := e | return
  let .fn ps _ _ := target | return
  let some fd := findFun prog f | return
  for (p, arg) in ((fnParamList ps).zip (funSig fd false).params).reverse do
    if p.conv == .owned && arg.conv == .read then
      if let some d := destructorOf prog p.ty then instRecord (.call d)

/-- Records the destructions of a call's borrowed temporaries, the last
made first. A parameter passed by ownership has its own destruction
sites in the called body. -/
def instBorrowed (prog : Program) (ps : List Param) (args : List Expr) : CheckM Unit := do
  for (p, arg) in (ps.zip args).reverse do
    instConversion prog p.ty arg
    if p.conv != .owned then instTemporary prog arg

mutual
/-- Temporary arguments destroyed inside an expression. The explicit drops
of named values are separate (`withDropStmt`). A search also calls
the comparison of its elements before destroying its argument (#194). -/
def instExprTemps (prog : Program) : Expr → CheckM Unit
  | .call f args => do
    instArgTemps prog args
    match callSig prog f with
    | .ok sig => instBorrowed prog sig.params args
    | .error _ => args.reverse.forM (instTemporary prog)
  | .funRef _ => pure ()
  | .callValue t c args => do
    instExprTemps prog c
    instArgTemps prog args
    if let .fn ps _ _ := t then instBorrowed prog (fnParamList ps) args
  | .method p m args => do
    instPlaceTemps prog p
    instArgTemps prog args
    let t ← placeTy prog p
    if (listInitElem t m).isSome then args.reverse.forM (instTemporary prog)
    if let .ok sig := methodSig prog t m args.length then
      for event in (searchEvents prog m t).reverse do instRecord event
      instBorrowed prog sig.params args
  | .binary _ a b => do instExprTemps prog a; instExprTemps prog b
  | .unary _ a | .temp _ a | .withDrops a _ _ _ => instExprTemps prog a
  | .place p | .transfer p | .copy p => instPlaceTemps prog p
  | .list t args => do
    instArgTemps prog args
    match t with
    | .list u | .array u _ => args.forM (instConversion prog u)
    | _ => pure ()
  | .listInit _ args => do
    instArgTemps prog args
    args.reverse.forM (instTemporary prog)
  | .int _ | .num _ | .bool _ | .str _ => pure ()

/-- Temporary arguments destroyed while computing a list of operands. -/
def instArgTemps (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | a :: args => do instExprTemps prog a; instArgTemps prog args

/-- Temporary arguments destroyed while computing a subscript. -/
def instPlaceTemps (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .field p _ | .transferred p => instPlaceTemps prog p
  | .index p i => do instPlaceTemps prog p; instExprTemps prog i
  | .deref _ e => instExprTemps prog e
end

/-- The unnamed results destroyed by a simple statement, including
the result of a discard after the temporaries of its expression. -/
def instStmtTemps (prog : Program) (fd : FunDecl) : Stmt → CheckM Unit
  | .decl x t (some e) => do
    instExprTemps prog e
    instConversion prog t e
    if x == "_" then instTemporary prog e
  | .expr e | .discard e => do
    instExprTemps prog e
    instTemporary prog e
  | .refDecl _ e => instExprTemps prog e
  | .ret (some e) => do
    instExprTemps prog e
    instConversion prog fd.result e
  | .assign p e => do
    instPlaceTemps prog p
    instExprTemps prog e
    if e matches .funRef _ then instConversion prog (← placeTy prog p) e
  | .print args => do
    instArgTemps prog args
    args.reverse.forM (instTemporary prog)
  | _ => pure ()

/-- The exits that affect reachability in the enclosing block. A `break`
can reach the statement after the innermost loop even when the test
is always true. -/
structure InstExits where
  fallsThrough : Bool := true
  breaks : Bool := false

/-- The condition itself is always reached, including both operands of
`and` and `or` (#346). Its operands die before either branch. -/
def instCond (prog : Program) (fd : FunDecl) (c : Expr) : CheckM (Option Bool) := do
  let test := stripExpr c
  checkCond prog test
  instExprTemps prog test
  (keptDrops (exprDrops c)).forM (checkSimple prog fd)
  pure (Expr.folding test).test

/-- At return the frame destroys the owned values still held, including
the owner of a returned field. A result moved out, or a slot declared
but never filled, no longer holds a value here. -/
def instReturnDrops (prog : Program) : CheckM Unit := do
  for v in (← get).vars do
    if v.access == .owned && v.held.contains [] then
      if let some d := destructorOf prog v.ty then instRecord (.call d)

mutual
/-- Instantiates the reachable statements of a block in order. A break on
one path can leave the loop even if a later statement on another returns. -/
def instBlock (prog : Program) (fd : FunDecl) : List Stmt → CheckM InstExits
  | [] => pure {}
  | s :: rest => do
    prepareRefs prog s
    let first ← instStmt prog fd s
    if !first.fallsThrough then return first
    let tail ← instBlock prog fd rest
    return { tail with breaks := first.breaks || tail.breaks }

/-- Checks an instantiation site. Type and flow have already checked the
full body. Keep both arms' events, but only values held on paths that
reach the end of the branch can still be destroyed on return. The copies
of a cleanup hold the same calls, so the one of the normal end stands for all.
The handler of a `with` is reached only by an error of its body (#1821). -/
def instStmt (prog : Program) (fd : FunDecl) : Stmt → CheckM InstExits
  | .ifElse c a b => do
    if (wayOf c).isSome then
      let before ← get
      let no ← instBlock prog fd b
      endScope prog before.vars.length
      return no
    let guard := guardedHead c
    let catches := c == .call "$try" []
    let test ← if guard then pure none else instCond prog fd c
    let before ← get
    let optional := catches && leavingBody a
    if catches then modify fun s => { s with raises := true }
    if catches then modify fun s => { s with tries := { depth := before.vars.length, cleanup := false } :: s.tries }
    let dead : InstExits := { fallsThrough := false }
    let yes ← if test == some false then pure dead else instBlock prog fd a
    leaveEdge
    endScope prog before.vars.length
    let afterYes ← get
    if catches then modify fun s => { s with tries := s.tries.drop 1 }
    if optional && !(afterYes.tries.head?.any (·.raised.isSome)) then
      modify fun s => { s with raises := before.raises }
      return yes
    if guard && !catches then
      if c == .call "$success" [] && !yes.fallsThrough then return yes
      -- What follows a protected body sends its errors past the handler.
      let own := if c == .call "$finally" [] then [] else afterYes.tries.take 1
      modify fun s => { s with tries := s.tries.drop own.length }
      let no ← instBlock prog fd b
      leaveEdge
      modify fun s => { s with tries := own ++ s.tries }
      endScope prog before.vars.length
      return { fallsThrough := yes.fallsThrough && no.fallsThrough
               breaks := yes.breaks || no.breaks }
    restoreKeeping { before with handling := before.handling || catches }
    let no ← if test == some true then pure dead else instBlock prog fd b
    endScope prog before.vars.length
    restoreKeeping (joinStates { afterYes with live := yes.fallsThrough }
      { (← get) with live := no.fallsThrough })
    modify fun s => { s with raises := before.raises, handling := before.handling }
    return { fallsThrough := yes.fallsThrough || no.fallsThrough
             breaks := yes.breaks || no.breaks }
  | .whileLoop c body => do
    let test ← instCond prog fd c
    if test == some false then return {}
    let before ← get
    let loop ← instBlock prog fd body
    restoreKeeping before
    return { fallsThrough := test != some true || loop.breaks }
  | .loopExit k => pure { fallsThrough := false, breaks := k == .breakLoop }
  | s => do
    for site in withDropStmt s do
      checkSimple prog fd site
      instStmtTemps prog fd site
    if s matches .ret _ | .expr (.call "$raise" _) | .expr (.withDrops (.call "$raise" _) ..) then
      instReturnDrops prog
      return { fallsThrough := false }
    return {}
end

/-- The calls of a reached body, in instantiation order, or the first
error of the body itself. -/
def instBody (prog : Program) (resolved : List Name) (fd : FunDecl) :
    Except CheckError (List InstEvent) := do
  let (_, last) ← (instBlock prog fd fd.body).run
    { vars := bodyStates prog fd, live := true, stale := [], changes := .empty, phase := .inst, resolved, raises := fd.raises }
  pure last.events

/-- Instantiates only the bodies called from `main` or from an exported
function (`exports`), using the explicit bodies `ir`, synthetic destructors
and derived field comparisons. Then no function that is always inlined may
call itself (`checkInlining`). -/
def checkInstBodies (decls ir : Program) (_strict : Bool) : Except Rejection Unit := do
  let resolved := resolvedInOrder ir
  let declared := (sourceBodies ir).map fun (w, fd) => (w, Thunk.mk fun _ => instBody ir resolved fd)
  let bodies := declared ++ synthesizedDestructors decls ++ derivedEqualities decls
  let exported := exports decls
  let visited ← ("main" :: exported.map (·.1)).foldlM (fun seen w => instantiate bodies (bodies.length + 1) w seen) []
  checkExports exported
  checkInlining decls bodies visited

/-- Checks a source program's instantiation tier on its elaboration. -/
def checkInst (prog : Program) (strict : Bool) : Except Rejection Unit :=
  checkInstBodies prog (elabProgram prog) strict

/-- Rejects explicit bodies where a part dies on its own on one path while
another assigns whole the field that holds it (`splitPart`). -/
def checkSplitParts (ir : Program) : Except Rejection Unit :=
  for (w, fd) in sourceBodies ir do
    if let some p := splitPart fd.body then throw ⟨w, .partiallyDestroyed (placeRoot p)⟩

/-- The value that the body at `w` would wrongly destroy (`abandonedValue`), in
the explicit bodies `edged` of the program `terms` (#2051). -/
def abandonedAtBody (terms : Program) (edged : Thunk Program) : Name → Option Name :=
  if anyExplicit terms then
    let bodies := Thunk.mk fun _ => sourceBodies edged.get
    let skipped := uncheckedEnds terms
    fun w => if skipped w then none else
      (bodies.get.lookup w).bind (abandonedValue edged.get)
  else fun _ => none

/-- Runs the type and flow checks on the supplied terms, the last of them on
their explicit bodies (`checkSplitParts`). Only their success forces the
explicit bodies for instantiation. A struct that does not meet a
requirement of a trait it conforms to is reported between the two, once
every body has been through the type phase (#1333). Of a program of several
files, the flow phase leaves out the bodies that the main file does not
reach (`flowPart`). `edged` holds the explicit bodies with the ways out of the
calls that may raise, for `abandonedAtBody`. -/
def checkTiers (terms : Program) (bodies : Thunk Program) (strict : Bool) (edged : Thunk Program := bodies) :
    Except Rejection Unit := do
  let missing ← checkDecls terms strict
  let (reached, kept) := flowPart terms
  checkFlow reached strict (missing.filter (kept ·.decl)) (abandonedAtBody terms edged)
  checkSplitParts bodies.get
  checkInstBodies terms bodies.get strict

/-- Checks a program: it is accepted, or rejected with the first error of
the type phase, or else of the flow phase, or else of the instantiation
phase, which the compiler reports in that order of tiers (`Phase`,
ADR-2026-11-21-1941). -/
def checkProgramAs (prog : Program) (strict : Bool) : Except Rejection Unit :=
  checkTiers prog (Thunk.mk fun _ => elabProgram prog) strict (Thunk.mk fun _ => edgedProgram prog)

/-- Rejects a program that the checker accepts, and that holds a constant
test that makes code dead (`programFolds`, #346), at its first test of an
`Int` or a list, as `typeMismatch`: its bodies are checked again in the
type phase with such a test rejected (`State.folds`), from the structs
that the declarations resolve in their order (`resolved`), found once for
them all (#880). -/
def checkFolded (prog : Program) (resolved : List Name := resolvedInOrder prog) :
    Except Rejection Unit :=
  for (w, fd) in sourceBodies prog do
    let _ ← (checkBody prog false .type .ends fd true (resolved := resolved)).mapError (⟨w, ·⟩)

/-- Checks the given terms, and rejects a program that holds a constant
test that makes code dead at its first test of an `Int` or a list
(`checkFolded`). -/
def checkWithBodies (terms : Program) (bodies : Thunk Program) (edged : Thunk Program := bodies) :
    Except Rejection Unit := do
  checkTiers terms bodies false edged
  if programFolds terms then checkFolded terms

/-- Checks a program: the type, flow and instantiation tiers, then the
folding pass of a program whose constant test makes code dead. A temporary
origin argument in a place's index is named and destroyed where the
compiler destroys it (#377). -/
def checkProgram (prog : Program) : Except Rejection Unit :=
  checkWithBodies prog (Thunk.mk fun _ => elabProgram prog) (Thunk.mk fun _ => edgedProgram prog)

/-- Checks source terms and returns the same elaboration used by the
instantiation pass. Rejection in the type or flow phase needs no elaboration. -/
def checkedElaboration (prog : Program) : Except Rejection Program :=
  let bodies := Thunk.mk fun _ => elabProgram prog
  (checkWithBodies prog bodies (Thunk.mk fun _ => edgedProgram prog)).map fun _ => bodies.get

/-- The checked pipeline has the existing source verdict and supplies its
elaboration on success. -/
theorem checkedElaboration_eq (prog : Program) :
    checkedElaboration prog = (checkProgram prog).map (fun _ => elabProgram prog) := rfl

end MojoGrimoire.Check
