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
Either drop may only end a part that is legal to destroy. An assignment
through a bound reference destroys its old target in place and retains
the reference for the store. The old value of an element that an operation
builds in place replaces, `target`, is destroyed there too (#309): it must
be live and may change, but it is not tracked as a part of its list. -/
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
  unless ifPresent || initialized v.uninit path do flowThrow (CheckError.uninitializedUse p)
  unless v.access.canChange do throw (CheckError.transferFromBorrowed p)
  checkPartEnd prog v path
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
      unless ifPresent || initialized v.uninit path do flowThrow (CheckError.uninitializedUse p)
      unless v.access.canChange do throw (CheckError.transferFromBorrowed p)
      checkPartEnd prog v path
      markMoved prog p) := by
  dsimp only [checkDrop]

/-- Checks the reads that locating the place `p` makes: the subscript of an
element reads the list, array or `Int` it indexes, and `q^` borrows `q`, so
each must be initialized. A bare variable or a field of one is only
located, and a value that was moved away may be there. -/
def locateReads (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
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

/-- A late getter, including one loaded while building a literal. -/
def getterOperand (prog : Program) : Expr → Bool
  | .call f _ | .withDrops (.call f _) _ _ _ => lateGetter prog f
  | .list _ es | .withDrops (.list _ es) _ _ _ => es.any (getterOperand prog)
  | _ => false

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
  let inPlace := if e matches .call .. | .method .. | .copy .. then target else none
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
  | .copy p => readBorrowingArgs prog [⟨.read, "source", (← placeTy prog p)⟩] [.place p] replaced
  | _ => pure ()

/-- Releases the places of a wrapped literal once its elements are read. -/
def checkArgLiteralDrops (prog : Program) : Expr → CheckM Unit
  | .withDrops (inner@(.list ..)) pre early post => do
    checkPreCall prog inner pre
    let _ ← endDrops prog (early ++ post) .noneType
  | _ => pure ()

/-- Checks the ownership annotations of an expression after its nested
expressions. A late getter carries them to load. -/
def checkCleanup (prog : Program) (e : Expr) (late : Bool) (target : Option Place) (pre post : List Place)
    (inner : Bool → CheckM Ty) : CheckM Ty := do
  let waits := late && (match e with
    | .call f _ => lateGetter prog f
    | .list .. => true
    | _ => false)
  let t ← inner waits
  if waits then return t
  checkPreCall prog e pre target
  endDrops prog post t

/-- The order of explicit operand loads. Fieldwise construction copies struct
fields first. Ordinary calls copy `var` arguments first. Both then load their
pending getters, followed by the remaining operands. -/
inductive LoadOrder where
  | source (moves : List Place) | getters | binary
  | arguments (params : List Param) (fieldwise : Bool)

/-- The parameter of a pending operand when it is a call argument. -/
def LoadOrder.param : LoadOrder → Nat → Option Param
  | .arguments ps _, i => ps[i]?
  | _, _ => none

/-- The priority of a pending operand. A one-element literal of `Int`
borrowed by a call retains its inner operand until argument loading. -/
def LoadOrder.rank (order : LoadOrder) (prog : Program) (i : Nat) (e : Expr) : Nat :=
  match order with
  | .source _ => 0
  | .getters | .binary => if getterOperand prog e then 1 else 2
  | .arguments ps fieldwise =>
    let p := ps[i]?
    let scalar := !fieldwise && p.any (·.conv != .owned)
    let operand := match e with
      | .list .int [a] | .temp _ (.list .int [a]) => if scalar then a else e
      | _ => e
    if getterOperand prog operand then 1
    else if p.any (fun prm => if fieldwise then prm.ty matches .struct _ else prm.conv == .owned) then 0
    else 2

/-- The pending-argument order of a named call, including fieldwise construction. -/
def callLoadOrder (prog : Program) (callee : Name) (ps : List Param) : LoadOrder :=
  .arguments ps ((findStruct prog callee).any fun sd => sd.init.isNone)

mutual
/-- Reads the operands of a getter at its load and consumes its own
cleanup before the following operand is loaded. A scalar literal retained
by a call loads its enclosed operand here and fills its named cell, if any. -/
def checkGetterLoad (prog : Program) (prm : Option Param) (moves : List Place) : Expr → CheckM Unit
  | .withDrops (.call f args) pre early post => do
    if lateGetter prog f then
      let sig ← lift (callSig prog f)
      checkGetterLoads prog args (callLoadOrder prog f sig.params)
      checkPreCall prog (.call f args) pre
      let _ ← endDrops prog (early ++ post) .noneType
    else readCaptured prog (.call f args)
  | .call f args => do
    if lateGetter prog f then
      let sig ← lift (callSig prog f)
      checkGetterLoads prog args (callLoadOrder prog f sig.params)
    else readCaptured prog (.call f args)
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
validated such places against the changes made while evaluating operands. -/
def checkGetterLoads (prog : Program) (es : List Expr) (order : LoadOrder) : CheckM Unit := do
  let moves := literalTransfers es ++ (match order with | .source ps => ps | _ => [])
  for rank in [0, 1, 2] do
    let mut i := 0
    for _member : e in es do
      if order.rank prog i e == rank then
        let moved := (order matches .source _) && (match e with
          | .place p => moves.any (overlaps · p)
          | _ => false)
        unless moved do checkGetterLoad prog (order.param i) moves e
        if order matches .source _ | .binary then checkArgLiteralDrops prog e
      i := i + 1
  if let .arguments params false := order then readBorrowingArgs prog params es []
termination_by (sizeOf es, 1)
end

/-- When cleanup or a deferred scalar fill is due, validate captured
operands at their scheduled loads. -/
def finishGetterLoads (prog : Program) (es : List Expr) (order : LoadOrder) (t : Ty) : CheckM Ty := do
  if gettersHaveCleanup prog es then checkGetterLoads prog es order
  pure t

/-- A literal used as an operand waits for the enclosing operation's
load. A literal built here loads the getters of its elements now. -/
def loadLiteral (prog : Program) (late : Bool) (es : List Expr) (t : Ty) : CheckM Ty :=
  if late then pure t else finishGetterLoads prog es (.source []) t

/-- The literal that a wrapped literal argument holds; any other
expression is itself. Elaboration wraps a literal argument with the drops
its build makes (`wrapLiteral`, `MojoGrimoire.Elab.Operands`), and the
checker checks the literal itself, the drops once the operation reads its
arguments (`checkArgLiteralDrops`). -/
def literalArg : Expr → Expr
  | .withDrops inner@(.list ..) _ _ _ => inner
  | e => e

/-- The expression that an argument is checked as: the argument itself
when it is an operand of a literal, which no call reads its arguments
after, and its inner literal otherwise. -/
def argChecked : ArgLoad → Expr → Expr
  | .operand, e => e
  | _, e => literalArg e

/-- An expression that is no wrapped literal is itself. -/
theorem literalArg_other {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    literalArg e = e := by
  cases e <;> first | rfl | exact absurd rfl (notDrops _ _ _ _)

/-- A place argument is checked as it is. -/
theorem argChecked_place (load : ArgLoad) (p : Place) : argChecked load (.place p) = .place p := by
  cases load <;> rfl

/-- An argument that is no wrapped literal is checked as it is. -/
theorem argChecked_other {load : ArgLoad} {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    argChecked load e = e := by
  cases load with
  | operand => rfl
  | call => exact literalArg_other notDrops
  | value => exact literalArg_other notDrops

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

/-- Checking a wrapped argument as its literal makes no expression larger. -/
theorem sizeOf_literalArg_le (e : Expr) : sizeOf (literalArg e) ≤ sizeOf e := by
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es => simp [literalArg]; omega
    | _ => simp [literalArg]
  | _ => simp [literalArg]

theorem sizeOf_argChecked_le (load : ArgLoad) (e : Expr) : sizeOf (argChecked load e) ≤ sizeOf e := by
  cases load with
  | operand => exact Nat.le_refl _
  | call => exact sizeOf_literalArg_le e
  | value => exact sizeOf_literalArg_le e

/-- Rechecks captured arguments, then performs any getter cleanups that
become due as a call loads them, then takes the places that a `var`
argument transfers (#572), and finally records the places the call
changes and gives its result. -/
def finishCall (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : List (List Place × Nat)) : CheckM Ty := do
  recheckArgs prog args marks
  unless late && lateGetter prog callee do
    let _ ← finishGetterLoads prog args (callLoadOrder prog callee sig.params) .noneType
  args.forM (checkArgLiteralDrops prog)
  for q in consumedArgs sig.params args do markMoved prog q
  for q in ← changedArgs prog sig.params args do changePlace prog q
  recheckIntElemArgs prog sig.params args marks
  instCall prog callee
  refResult prog asRef sig args

end MojoGrimoire.Check
