import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.Exit

/-!
The explicit ownership operations of elaborated programs. A destruction
requires live owned storage and a legal end to the value. A delayed
getter retains both its source locations and its cleanup until load.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The part at `path` must be allowed to end before replacement or
destruction. -/
def checkPartEnd (prog : Program) (v : VarState) (path : Path) : CheckM Unit := do
  let ts := (if (above path v.touched).isEmpty then [] else [[]]) ++ atOrBelow path v.touched
  if cannotEnd prog (partTy prog v.ty path) (partsWithin path v.uninit) (atOrBelow path v.moved)
      (partsWithin path v.held) ts (atOrBelow path v.pieces) 0 then
    flowThrowAt .ends (CheckError.partiallyDestroyed v.name)

/-- Checks an explicit destruction. A strict drop needs an initialized
slot, including a struct whose fields were all initialized separately.
Either drop may only end a part that is legal to destroy. An assignment
through a bound reference destroys its old target in place and retains
the reference for the store. -/
def checkDrop (prog : Program) (p : Place) (ifPresent : Bool) : CheckM Unit := do
  dropCall prog p
  let (x, path) := splitPlace p
  let v ← lookup x
  if !ifPresent && (v.access matches .alias ..) && (← get).phase == .inst then return
  let _ ← placeTy prog p
  if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
  unless ifPresent || initialized v.uninit path do flowThrow (CheckError.uninitializedUse p)
  unless v.access.canChange do throw (CheckError.transferFromBorrowed p)
  checkPartEnd prog v path
  markMoved prog p

mutual
/-- The places that the `withDrops` in the place `p` destroy, in order. -/
def placeDrops : Place → List Place
  | .var _ => []
  | .field p _ => placeDrops p
  | .index p i => placeDrops p ++ exprDrops i
  | .transferred p => placeDrops p

/-- The places that the `withDrops` in the expression `e` destroy, in the
order in which elaboration destroys them: an operation's operands' first,
then those destroyed before it is performed, then after. -/
def exprDrops : Expr → List Place
  | .place p | .transfer p | .copy p => placeDrops p
  | .call _ args | .list _ args | .listInit _ args => exprsDrops args
  | .method p _ args => placeDrops p ++ exprsDrops args
  | .unary _ a => exprDrops a
  | .binary _ a b => exprDrops a ++ exprDrops b
  | .withDrops e pre early post => exprDrops e ++ pre ++ early ++ post
  | .temp _ e => exprDrops e
  | .int _ | .bool _ | .str _ => []

/-- The places that the `withDrops` in the expressions `es` destroy. -/
def exprsDrops : List Expr → List Place
  | [] => []
  | e :: es => exprDrops e ++ exprsDrops es
end

mutual
/-- Whether a deferred getter or any of its pending getter arguments has
explicit cleanup to check at load. -/
def getterHasCleanup (prog : Program) : Expr → Bool
  | .withDrops (.call f args) pre early post =>
    lateGetter prog f && (!pre.isEmpty || !early.isEmpty || !post.isEmpty || gettersHaveCleanup prog args)
  | .call f args => lateGetter prog f && gettersHaveCleanup prog args
  | _ => false

/-- Whether any operand carries cleanup until its getter is called. -/
def gettersHaveCleanup (prog : Program) : List Expr → Bool
  | [] => false
  | e :: es => getterHasCleanup prog e || gettersHaveCleanup prog es
end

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
    else checkDrop prog p false
  pure t

/-- The order used by operations that load getter operands before other values. -/
def getterOperand (prog : Program) : Expr → Bool
  | .call f _ | .withDrops (.call f _) _ _ _ => lateGetter prog f
  | _ => false

/-- The source locations retained by an already evaluated operand. -/
def readCaptured (prog : Program) (e : Expr) : CheckM Unit := do
  let ps ← match e with
    | .place p => pure [p]
    | .temp x _ => pure [.var x]
    | _ => locsOf prog e
  for p in ps do discard (readPlace prog p)

/-- A borrowing argument still needs its referent when the callee starts.
By-value arguments were loaded before the pre-call destruction. -/
def readBorrowingArgs (prog : Program) (params : List Param) (args : List Expr)
    (replaced : List Place) : CheckM Unit := do
  for (param, arg) in params.zip args do
    unless passedByValue param || param.conv == .out do
      readCaptured prog arg
      unless replaced.isEmpty do
        let origins ← match arg with
          | .place p => pure (resolvePlace (← get).vars p)
          | _ => locsOf prog arg
        if let some origin := origins.find? (fun p => replaced.any (overlaps p)) then
          throw (CheckError.invalidatedReference origin)

/-- Releases the operands due before a call and validates the locations
that it borrows across that release. A call building its result in place
may end the old target through the reference being assigned. -/
def checkPreCall (prog : Program) (e : Expr) (pre : List Place) (target : Option Place := none) :
    CheckM Unit := do
  if pre.isEmpty then return
  let inPlace := if e matches .call .. | .method .. then target else none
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
  | _ => pure ()

/-- Checks the ownership annotations of an expression after its nested
expressions. A late getter carries them to load. -/
def checkCleanup (prog : Program) (e : Expr) (late : Bool) (target : Option Place) (pre post : List Place)
    (inner : Bool → CheckM Ty) : CheckM Ty := do
  let waits := late && (match e with | .call f _ => lateGetter prog f | _ => false)
  let t ← inner waits
  if waits then return t
  checkPreCall prog e pre target
  endDrops prog post t

mutual
/-- Reads the operands of a getter at its load and consumes its own
cleanup before the following operand is loaded. -/
def checkGetterLoad (prog : Program) : Expr → CheckM Unit
  | .withDrops (.call f args) pre early post => do
    if lateGetter prog f then
      checkGetterLoads prog args true
      checkPreCall prog (.call f args) pre
      let _ ← endDrops prog (early ++ post) .noneType
    else readCaptured prog (.call f args)
  | .call f args => do
    if lateGetter prog f then checkGetterLoads prog args true else readCaptured prog (.call f args)
  | e => readCaptured prog e
termination_by e => (sizeOf e, 0)

/-- Reads an operation's captured operands in order, getters first when
the operator requests it. -/
def checkGetterLoads (prog : Program) (es : List Expr) (gettersFirst : Bool) : CheckM Unit := do
  if gettersFirst then
    for _member : e in es do if getterOperand prog e then checkGetterLoad prog e
    for _member : e in es do unless getterOperand prog e do checkGetterLoad prog e
  else
    for _member : e in es do checkGetterLoad prog e
termination_by (sizeOf es, 1)
end

/-- Once a getter owns a pending cleanup, later loads must be validated
against the state left by that cleanup. -/
def finishGetterLoads (prog : Program) (es : List Expr) (gettersFirst : Bool) (t : Ty) : CheckM Ty := do
  if gettersHaveCleanup prog es then checkGetterLoads prog es gettersFirst
  pure t

/-- Rechecks captured arguments, then performs any getter cleanups that
become due as a call loads them. A deferred getter loads its own arguments
at the outer operation. -/
def finishCall (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : List (List Place × Nat)) : CheckM Ty := do
  recheckArgs prog args marks
  unless late && lateGetter prog callee do
    let _ ← finishGetterLoads prog args true .noneType
  for q in ← changedArgs prog sig.params args do changePlace prog q
  instCall prog callee
  refResult prog asRef sig args

end MojoGrimoire.Check
