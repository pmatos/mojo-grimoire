import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.ErrorEdge
import MojoGrimoire.Check.ArgLoad
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.Steps

/-!
The explicit ownership operations of elaborated programs. A destruction
requires live owned storage and a legal end of the value. A late
getter retains both its source locations and its cleanup until load.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A part moved out whole starts afresh. Only the touches below it
survive for its end, including any field moved from a whole owner on
another branch. Overwriting a live refill inside a moved field would
destroy part of that field before it has been restored (#145). A tuple
taken apart ends with the elements left in it (`movesApart`, #1332). -/
def cannotEndPart (prog : Program) (v : VarState) (path : Path) : Bool :=
  let ts := if path.isEmpty then v.touched else below path v.touched
  let replacesRefill := !path.isEmpty && v.held.contains path && (above path v.moved).any (!·.isEmpty)
  !movesApart v.name && (replacesRefill || cannotEnd prog (partTy prog v.ty path) (partsWithin path v.uninit)
    (atOrBelow path v.moved) (partsWithin path v.held) ts (atOrBelow path v.pieces) 0)

/-- The part at `path` must be allowed to end before replacement or
destruction. -/
def checkPartEnd (prog : Program) (v : VarState) (path : Path) : CheckM Unit := do
  if cannotEndPart prog v path then
    flowThrowAt .ends (CheckError.partiallyDestroyed v.name)

/-- Checks the destruction in place of the old value that an assignment
replaces, the element `p` or the place a reference bound with `ref` points
to: it must be live and may change (#251, #309). Nothing is marked moved:
the store gives the place a new value. -/
def checkReplaced (prog : Program) (p : Place) (v : VarState) (path : Path) : CheckM Unit := do
  if v.access.canChange then
    discard (readPlace prog p)
    checkPartEnd prog v path
  else (throw (CheckError.immutablePlace p) : CheckM Unit)

/-- The steps of `checkReplaced`: a proof reaches them through this lemma
rather than by unfolding it (ADR-2026-12-04-1042). A place that may change
is read and its end checked, and one that may not is rejected. -/
theorem checkReplaced_steps (prog : Program) (p : Place) (v : VarState) (path : Path) :
    checkReplaced prog p v path = (do
      if v.access.canChange then
        discard (readPlace prog p)
        checkPartEnd prog v path
      else (throw (CheckError.immutablePlace p) : CheckM Unit)) := by
  dsimp only [checkReplaced]

/-- Checks an explicit destruction. A strict drop needs an initialized
slot, including a struct whose fields were all initialized separately.
Either drop may only end a part that is legal to destroy, but the
conditional cleanup of a value being built, which an error leaves partly
built, destroys only the fields it holds. An assignment
through a bound reference destroys its old target in place and retains
the reference for the store. The old value of an element that an operation
builds in place replaces, `target`, is destroyed there too (#309): it must
be live and may change, but it is not tracked as a part of its list. A tuple
taken apart (`movesApart`) ends with what is left in it. -/
def checkDrop (prog : Program) (p : Place) (ifPresent : Bool) (target : Option Place := none) :
    CheckM Unit := do
  dropCall prog p
  let (x, path) := splitPlace p
  let v ← lookup x
  if !ifPresent && (v.access matches .alias ..) && (← get).phase == .inst then return
  if splitPlace.indexed p && target == some p then
    checkReplaced prog p v path
    return
  let _ ← placeTy prog p
  if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
  unless ifPresent || movesApart x || initialized v.uninit path do flowThrow (CheckError.uninitializedUse p)
  unless v.access.canEnd do throw (CheckError.transferFromBorrowed p)
  unless ifPresent && v.access == .constructing do checkPartEnd prog v path
  markMoved prog p

/-- The steps of `checkDrop`: a proof reaches them through this lemma rather
than by unfolding it (ADR-2026-12-04-1042). The destructor is recorded and
the receiver looked up; an alias drop in the instantiation phase and the
end of the element that an assignment builds its value in are decided
there, and any other place ends by a strict destruction. -/
theorem checkDrop_steps (prog : Program) (p : Place) (ifPresent : Bool) (target : Option Place) :
    checkDrop prog p ifPresent target = (do
      dropCall prog p
      let (x, path) := splitPlace p
      let v ← lookup x
      if !ifPresent && (v.access matches .alias ..) && (← get).phase == .inst then return
      if splitPlace.indexed p && target == some p then
        checkReplaced prog p v path
        return
      let _ ← placeTy prog p
      if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
      unless ifPresent || movesApart x || initialized v.uninit path do flowThrow (CheckError.uninitializedUse p)
      unless v.access.canEnd do throw (CheckError.transferFromBorrowed p)
      unless ifPresent && v.access == .constructing do checkPartEnd prog v path
      markMoved prog p) := by
  dsimp only [checkDrop]

/-- Checks the reads that locating the place `p` makes: the subscript of an
element reads the list, array or `Int` it indexes, and `q^` borrows `q`, so
each must be initialized. A bare variable or a field of one is only
located, and a value that was moved away may be there. -/
def locateReads (prog : Program) : Place → CheckM Unit
  | .var _ | .deref .. => pure ()
  | .field p _ => locateReads prog p
  | .index p _ => do discard (readPlace prog p); locateReads prog p
  | .transferred p => do discard (readPlace prog p); locateReads prog p

/-- The steps of `locateReads` (ADR-2026-12-04-1042). -/
theorem locateReads_var (prog : Program) (x : Name) :
    locateReads prog (.var x) = pure () := rfl

/-- A field of a place only locates the place it is in. -/
theorem locateReads_field (prog : Program) (p : Place) (f : Name) :
    locateReads prog (.field p f) = locateReads prog p := rfl

/-- An element reads the container it indexes, which must be initialized,
and then locates it. -/
theorem locateReads_index (prog : Program) (p : Place) (i : Expr) :
    locateReads prog (.index p i) = (do discard (readPlace prog p); locateReads prog p) := rfl

/-- `q^` borrows `q`, which must be initialized, and then locates the
place. -/
theorem locateReads_transferred (prog : Program) (p : Place) :
    locateReads prog (.transferred p) =
      (do discard (readPlace prog p); locateReads prog p) := rfl

mutual
/-- Whether a deferred getter or any of its pending getter arguments has
explicit cleanup to check at load. -/
def getterHasCleanup (prog : Program) : Expr → Bool
  | .withDrops (.call f args) pre early post =>
    lateGetter prog f && (!pre.isEmpty || !early.isEmpty || !post.isEmpty || gettersHaveCleanup prog args)
  | .call f args => lateGetter prog f && gettersHaveCleanup prog args
  | .withDrops (.place (.index _ i)) pre early post =>
    !pre.isEmpty || !early.isEmpty || !post.isEmpty || getterHasCleanup prog i
  | .list _ es => gettersHaveCleanup prog es
  | .withDrops (.list ..) .. => true
  | .temp _ (.list .int [_]) => true
  | _ => false

/-- Whether any operand carries cleanup until its getter is called. -/
def gettersHaveCleanup (prog : Program) : List Expr → Bool
  | [] => false
  | e :: es => getterHasCleanup prog e || gettersHaveCleanup prog es
end

/-- The places that the outermost `withDrops` of `e` destroys, in order. A
call of `range` that builds a list releases them once its arguments are
read. -/
def wrappedDrops : Expr → List Place
  | .withDrops _ pre early post => pre ++ early ++ post
  | _ => []

/-- Checks each destruction performed at an expression boundary. -/
def endDrops (prog : Program) (ps : List Place) (t : Ty) (target : Option Place := none) :
    CheckM Ty := do
  let mut replaced := false
  for p in ps do
    let v ← lookup (splitPlace p).1
    if v.access matches .alias .. then
      unless target == some p && !replaced do throw (CheckError.transferFromElement p)
      unless v.access.canChange do throw (CheckError.immutablePlace p)
      discard (readPlace prog p)
      for q in resolvePlace (← get).vars p do
        let (x, path) := splitPlace q
        checkPartEnd prog (← lookup x) path
      dropCall prog p
      replaced := true
    else checkDrop prog p false target
  pure t

/-- The source locations retained by an already evaluated operand. -/
def readCaptured (prog : Program) (e : Expr) : CheckM Unit := do
  let ps ← match e with
    | .place p => pure [p]
    | .temp x _ => pure [.var x]
    | _ => locsOf prog e
  for p in ps do discard (readPlace prog p)

/-- A borrowing argument, or the place a copy reads, still needs its
referent when its operation starts. By-value arguments were loaded before
the pre-call destruction. -/
def readBorrowingArgs (prog : Program) (params : List Param) (args : List Expr)
    (replaced : List Place) : CheckM Unit := do
  for (param, arg) in params.zip args do
    let namedLiteral := param.conv != .owned && (arg matches .temp _ (.list .int [_]))
    if namedLiteral || (!passedByValue prog param && param.conv != .out) then
      readCaptured prog arg
      unless replaced.isEmpty do
        let origins ← match arg with
          | .place p => pure (resolvePlace (← get).vars p)
          | _ => locsOf prog arg
        if let some origin := origins.find? (fun p => replaced.any (overlaps p)) then
          throw (CheckError.invalidatedReference origin)

/-- Releases the operands due before a call or a copy and validates the
locations that it borrows across that release. A call or a copy building its
result in place may end the old target through the reference being assigned. -/
def checkPreCall (prog : Program) (e : Expr) (pre : List Place) (target : Option Place := none) :
    CheckM Unit := do
  if pre.isEmpty then return
  let inPlace := if e matches .call .. | .method .. | .copy .. | .place .. then target else none
  let _ ← endDrops prog pre .noneType inPlace
  let mut replaced := []
  if let some p := inPlace then
    if pre.contains p && (← lookup (splitPlace p).1).access matches .alias .. then
      replaced := resolvePlace (← get).vars p
  match e with
  | .call f args =>
    if let .ok sig := callSig prog f then readBorrowingArgs prog sig.params args replaced
  | .method p m args =>
    if let .ok sig := methodSig prog (← placeTy prog p) m args.length then
      readBorrowingArgs prog sig.allParams (.place p :: args) replaced
  | .copy p | .place p => readBorrowingArgs prog [⟨.read, "source", (← placeTy prog p)⟩] [.place p] replaced
  | _ => pure ()

/-- Releases the places of a wrapped literal once its elements are read. -/
def checkArgLiteralDrops (prog : Program) : Expr → CheckM Unit
  | .withDrops (inner@(.list ..)) pre early post => do
    checkPreCall prog inner pre
    let _ ← endDrops prog (early ++ post) .noneType
  | _ => pure ()

/-- Checks the ownership annotations of an expression after its nested
expressions. A late getter carries them to load, and so do the element of
an `Int` that elaboration marks as read late (`MojoGrimoire.Elab.markLate`)
and a literal operand, but not one built in its turn (`standing`). What
the call's reference replaces, `target`, dies after it. -/
def checkCleanup (prog : Program) (e : Expr) (late : Bool) (target : Option Place) (pre post : List Place)
    (inner : Bool → CheckM Ty) : CheckM Ty := do
  let standing := (← get).standing
  let waits := late && (match e with
    | .call f _ => lateGetter prog f
    | .list .. => !standing
    | .place (.index _ _) => true
    | _ => false)
  let t ← inner waits
  if waits then return t
  checkPreCall prog e pre target
  if let some p := target then if post.contains p then
    readBorrowingArgs prog [⟨.read, "source", t⟩] [e] (resolvePlace (← get).vars p)
  endDrops prog post t target

mutual
/-- Reads the operands of a getter at its load and consumes its own
cleanup, and that of its literal arguments (#783), before the following
operand is loaded. A scalar literal retained
by a call loads its enclosed operand here and fills its named cell, if any. -/
def checkGetterLoad (prog : Program) (prm : Option Param) (moves : List Place) : Expr → CheckM Unit
  | .withDrops (.call f args) pre early post => do
    if lateGetter prog f then
      let sig ← lift (callSig prog f)
      checkGetterLoads prog args (callLoadOrder prog f sig.params) (some f)
      args.forM (checkArgLiteralDrops prog)
      checkPreCall prog (.call f args) pre
      let _ ← endDrops prog (early ++ post) .noneType
    else readCaptured prog (.call f args)
  | .call f args => do
    if lateGetter prog f then
      let sig ← lift (callSig prog f)
      checkGetterLoads prog args (callLoadOrder prog f sig.params) (some f)
      args.forM (checkArgLiteralDrops prog)
    else readCaptured prog (.call f args)
  | .withDrops (.place (.index q i)) pre early post => do
    readCaptured prog (.place q)
    checkPreCall prog (.place (.index q i)) pre
    let _ ← endDrops prog (early ++ post) .noneType
  | .list _ es | .withDrops (.list _ es) _ _ _ => checkGetterLoads prog es (.source moves)
  | .temp x (.list .int [e]) => do
    if prm.any (·.conv != .owned) then
      checkGetterLoad prog none moves e
      let _ ← checkTemp x .int
    else discard (readPlace prog (.var x))
  | e => readCaptured prog e
termination_by e => (sizeOf e, 0)

/-- Reads captured operands in order within each priority. Calls and
`print` retain the literal inside a wrapper (`argChecked`, `printArg`).
A binary operand or a literal element with a deferred getter releases
the wrapper here too, after the getter. A literal reads places that
direct transfers move before those moves. `recheckLiterals` has already
validated such places against the changes made while evaluating operands.
An argument of `callee` built in its turn is not loaded again
(`argInTurn`), but a scalar literal in its named cell, which its turn
leaves to the load. -/
def checkGetterLoads (prog : Program) (es : List Expr) (order : LoadOrder)
    (callee : Option Name := none) : CheckM Unit := do
  let moves := literalTransfers es ++ (match order with | .source ps => ps | _ => [])
  for step in order.steps do
    let mut i := 0
    for _member : e in es do
      if order.step prog i e == step then
        let moved := (order matches .source _) && (match e with
          | .place p => moves.any (overlaps · p)
          | _ => false)
        unless moved || loadsBack prog (order.param i) e do
          unless (← argInTurn prog callee (order.param i) e) && !(e matches .temp _ (.list .int [_])) do
            checkGetterLoad prog (order.param i) moves e
        if order matches .source _ | .binary _ then checkArgLiteralDrops prog e
      i := i + 1
  if let .arguments params false _ := order then readBorrowingArgs prog params es []
termination_by (sizeOf es, 1)
end

/-- When cleanup or a deferred scalar fill is due, validate captured
operands at their scheduled loads. -/
def finishGetterLoads (prog : Program) (es : List Expr) (order : LoadOrder) (t : Ty) : CheckM Ty := do
  if gettersHaveCleanup prog es then checkGetterLoads prog es order
  pure t

/-- A literal used as an operand waits for the enclosing operation's
load. A literal built here loads the getters of its elements now. One that
stands does not load the literals among them, which it built in their turn
(`standing`). -/
def loadLiteral (prog : Program) (late : Bool) (es : List Expr) (t : Ty) : CheckM Ty := do
  if late then return t
  let pending := if (← get).standing then es.filter (!builtInTurn ·) else es
  finishGetterLoads prog pending (.source []) t

/-- Rechecks the places `ls` of the elements `es` of a literal argument
once it is built. One that stands is built now: what its elements move is
uninitialized afterwards, and its getters are loaded. -/
def buildArg (prog : Program) (es : List Expr) (t : Ty)
    (ls : List (List Place × Nat)) : CheckM Unit := do
  recheckBuilt prog es ls
  if (← get).standing then
    discard (loadStanding prog es (loadLiteral prog false es t))

/-- The places `l` of the argument `e`, checked as `load`, that the call
still reads: none for an `assigned` literal, whose own drops are made. -/
def argLocs (prog : Program) (load : ArgLoad) (e : Expr) (l : List Place × Nat) :
    CheckM (List Place × Nat) := do
  if load matches .assigned then
    checkArgLiteralDrops prog e
    pure ([], l.2)
  else pure l

/-- An argument that is not a wrapped literal has no drops to defer. -/
theorem checkArgLiteralDrops_other (prog : Program) {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    checkArgLiteralDrops prog e = pure () := by
  cases e <;> first | rfl | exact absurd rfl (notDrops _ _ _ _)

/-- Arguments that are no wrapped literals defer no drops. -/
theorem forM_checkArgLiteralDrops_other (prog : Program) (es : List Expr)
    (h : ∀ e ∈ es, ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    es.forM (checkArgLiteralDrops prog) = pure () := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ha := checkArgLiteralDrops_other prog (h a (.head es))
    simp only [List.forM_eq_forM, List.forM_cons, ha, pure_bind] at ih ⊢
    exact ih fun e m inner pre early post => h e (List.mem_cons_of_mem a m) inner pre early post

/-- Reads the operands of the arguments `args` stored back once a call is
done (`loadsBack`), which their loads skipped, and performs their cleanups,
the last argument first (#1582): each reads its index again, with the
getters in it, and releases what it last uses then. -/
def backDrops (prog : Program) : List Param → List Expr → CheckM Unit
  | prm :: prms, a :: args => do
    backDrops prog prms args
    if loadsBack prog (some prm) a then
      if let .withDrops (.place (.index _ i)) .. := a then
        if i matches .withDrops (.call ..) .. then checkGetterLoad prog none [] i
      checkGetterLoad prog none [] a
  | _, _ => pure ()

/-- Rechecks captured arguments, but one built in its turn
(`loadedArgs`), whose steps are checked then, then performs any getter cleanups that become due as a
call loads them, then takes the places that a `var`
argument transfers (#572), leaves by its error edge if it can raise
(`leaveEdge`), and finally records the places the call
changes, with those of its late getters, once its steps are checked
(`recordCall`), and gives its result. The action `changed` runs once, after those
transfers, in the state they leave. -/
def finishCallWith (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : List (List Place × Nat)) (changed : CheckM (List Place)) : CheckM Ty := do
  checkRaises (match calleeStruct prog callee with
    | some sd => sd.init.any (·.raises)
    | none => (findCallee prog callee).any (·.raises))
  let pending := pendingArgs callee args
  let loaded ← loadedArgs prog callee sig.params pending
  let order := callLoadOrder prog callee sig.params
  recheckArgs prog loaded marks
  unless late && lateGetter prog callee do
    let _ ← finishGetterLoads prog loaded order .noneType
    pending.forM (checkArgLiteralDrops prog)
  for q in takenArgs sig.params pending do markMoved prog q
  leaveEdge prog
  recordCall prog late callee loaded order (← changed)
  recheckIntElemArgs prog sig.params args marks
  backDrops prog sig.params args
  instCall prog callee
  refResult prog asRef sig args

/-- Completes an ordinary call, discovering changed places from its arguments. -/
def finishCall (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : List (List Place × Nat)) : CheckM Ty :=
  finishCallWith prog asRef late callee sig args marks (changedArgs prog sig.params args)

end MojoGrimoire.Check
