import MojoGrimoire.Check.WriteCalls
import MojoGrimoire.Check.ElemOrder
import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.ForeignKinds
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Check.PointerUse
import MojoGrimoire.Check.BorrowedViews
import MojoGrimoire.Core.AtomicRules

/-!
Shared checks at a call site, after resolving its name. A call may
supply its argument locations from the expressions or from a prepared
tree of the same expressions.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How the arguments of the operation `f` on a text fit its parameters: as
those of one of several overloads for the operators of a literal, the
equality of texts, the conversion from bytes, every comparison of a view, and the forms of a method
that gives a view. A method of a struct with overloads is one of them too (`calleeFit`). -/
def textFit (f : Name) : Fit :=
  match stringOp f with
  | some (.text (.decode _)) | some (.text .decodeLossy) => .init .string
  | some (.view (.decode _)) => .init textSpan
  | some (.pieces (.split ..) _) => .overload "split"
  | some (.view op) => (op.overloaded.map Fit.overload).getD .call
  | some op@(.compare c) =>
    if op.overloaded && literalOperatorCall f || c matches .eq | .ne && !stringLiteralCall f ||
      (viewedArgs f).2.contains 0 then .overload f else .call
  | some op => if literalOperatorCall f && op.overloaded then .overload f else .call
  | none => calleeFit f

/-- Argument locations, arity, exclusivity and result in evaluation
order. The late getters among the arguments wait for the call
(`slotted`). The String conversion to `Int` may raise, even on a known input,
and so may a String's `format`, though a literal's does not.
Like any other call, it checks its arguments first. The own errors of
arguments that have turns come before any misfit, as they are written
(`misfitsInTurn`). A conditional that is a reference to one of two places
(`pickName`) borrows only the one that it chooses, so the two may overlap.
What the callee is tells more of its locations (`callLocations`). -/
def checkInvocation (prog : Program) (f : Name) (sig : Signature) (n : Nat)
    (typing : CheckM Unit) (locations : CheckM (List PassedLoc))
    (check : Fit → CheckM (List (List Place × Nat)))
    (finish : List (List Place × Nat) → CheckM Ty) : CheckM Ty := do
  let op := stringOp f
  -- The conditions of an operation on vectors come after its arguments.
  let finish := fun marks => do
    (vectorFault f).forM instThrow
    finish marks
  let fit := if (calleeStruct prog f).isSome then Fit.init (.struct (calleeName f))
    else if f == fromAddress then .init .unknown
    else boundFit prog f sig.params (textFit f)
  let locs ← if (pickArg? f).isSome then pure [] else callLocations (calleeName f) sig.params <$> locations
  if !(calleeTurns f).1.isEmpty && (← get).phase == .type then
    let s ← get
    typing
    set s
  callOrder typing
    (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length n) locs (check fit)
    fun marks => do
      if let some op := op then checkRaises (op.raises (stringLiteralCall f))
      finish marks

/-- Checks the position that a subscript of a text by a unit gives: a
negative byte that the program's text fixes is rejected once the function is
instantiated, while a codepoint or a bound of a slice is found out of range
only as the program runs. -/
def checkTextPosition (f : Name) (args : List Expr) : CheckM Unit := do
  let (some (.view (.item .byte)), [_, i]) := (stringOp f, args) | return
  let some k := constInt i | return
  if k < 0 then instRecord (.fail (.negativeIndex (.index (.var "") i)))

/-- Instantiates what writes a value of the type `t`: the loop over a list,
whose elements must be copyable (`writesUncopyable`), and the writers of its
structs (`writtenStructs`). -/
def checkWriters (prog : Program) (t : Ty) : CheckM Unit := do
  if writesUncopyable prog t then instThrow (.violatedConstraint t "Copyable")
  for s in writtenStructs prog t do instRecord (.call (methodCallee s writeMethod))

/-- Instantiates what a `format` or a `join` of a text, the operation `f`,
writes with (#2056): `format` has the text that `print` writes and the one
that `repr` gives of each of its arguments, whichever its template asks
for. -/
def checkTextWriters (prog : Program) (f : Name) : CheckM Unit := do
  match stringOp f with
  | some (.join t) => checkWriters prog t
  | some (.format ts) =>
    for t in ts do checkWriters prog t
    for g in shownBy f do if (findFun prog g).isSome then instRecord (.call g)
  | _ => pure ()

/-- Rejects a call of `f` whose values in brackets do not fit it, once its function is
instantiated (#1906): an operation of an `Atomic` that does not take its ordering
(`refusesOrdering`), and a `prefetch` for writing whose pointer only reads (`writingAdvice`). -/
def checkOptions (prog : Program) (f : Name) (args : List Expr) : CheckM Unit := do
  if refusesOrdering f args then instThrow (.violatedConstraint .unknown "ordering")
  if (libraryFunction? f).any (·.1 == writingAdvice) then
    if let some (some (.listIter _ (.pointer .reading _))) := (← args.mapM (operandTy prog)).head? then
      instThrow (.violatedConstraint .unknown "MutPointer")

/-- The result of a method of a literal: its copy is a literal of the
same text, and so is the sum of two literals (#238). The template of a
literal's `format` is checked when its function is instantiated, against
the number of arguments (`formatTemplate`), and so is a part of a value that
lacks a trait (`lacking`). Any other callee names the
origins of its arguments in its result (`settledSig`, #1822). -/
def literalResult (prog : Program) (f : Name) (sig : Signature) (args : List Expr) :
    CheckM Signature := do
  checkTextPosition f args
  if let some k := lackedTrait? f then instThrow (.violatedConstraint .unknown k)
  checkOptions prog f args
  checkTextWriters prog f
  -- What `repr` gives of a list is written by a loop over it, as `print` writes one.
  if let (some (g, _), prm :: _) := (libraryFunction? f, sig.params) then
    if g == reprWriter && writesUncopyable prog prm.ty then instThrow (.violatedConstraint prm.ty "Copyable")
  unless stringLiteralCall f do return ← settledSig prog sig none args
  let ts ← args.mapM (operandTy prog)
  if let (some (.format _), some (some (.str text))) := (stringOp f, ts.head?) then
    if (formatTemplate text (args.length - 1)) matches .error _ then
      instThrow (.violatedConstraint (.str text) "format")
  pure (match (stringOp f).bind (·.literalResult ts) with
    | some t => { sig with result := t }
    | none => sig)

/-- Whether `e` is `None`, the value, where no variable has that name. A
function returning a reference that returns it returns a value of type
`None`, which has no memory origin (#835). -/
def noneValue : Expr → CheckM Bool
  | .call f [] => pure (f == noneCall)
  | .place (.var "None") => do pure !((← get).vars.any (·.name == "None"))
  | _ => pure false

/-- A non-writable value fails String construction at the initializer.
For `print`, the same value lacks the required writing operation. -/
def writableArg (prog : Program) (construct : Bool) (e : Expr) (value : CheckM Ty) : CheckM Unit := do
  if construct && (← noneValue e) then throw (.noMatchingInit .string)
  if unresolvedPrint e then
    throw (if construct then .noMatchingInit .string else .typeMismatch .unknown .unknown)
  let t ← value
  unless printable prog t do
    throw (if construct then .noMatchingInit .string else .notPrintable t)
  checkWriters prog t
  requireWritten e t

/-- Checks the types of the `sep` and the `end` among the arguments `args`,
in the order of the parameters: `print` takes any text, a view too, and
`String`, when `construct`, only one that the program holds from its start (#1740, #2504). -/
def checkLayout (prog : Program) (construct : Bool) (args : List Expr) : CheckM Unit := do
  let (some l, given) := splitLayout args | return
  for i in [l.sep, l.stop] do
    if let some e := i.bind (given[·]?) then
      match construct, ← operandTy.argumentTy prog e with
      | _, some (.str _) | false, some .string => pure ()
      | false, some (.listIter (.struct "$text") _) => pure ()
      | _, t => unless t == some staticText do
        throw (if construct then .noMatchingInit .string else .typeMismatch .string (t.getD .unknown))

/-- The pointer whose text the operand `e` is (`pointerText`), and any other operand itself. -/
def shownPointer (e : Expr) : Expr :=
  match e with
  | .method p m [] => if m == pointerText then .place p else e
  | _ => e

/-- Rejects two operands among `es` that reach one place, one of them by a
pointer that may change it: `print(p, p)` passes two, and so does
`print(p, a)` for a pointer `p` to `a` (#1822). -/
def checkPointerAccess (prog : Program) (es : List Expr) : CheckM Unit := do
  let env := scopeOrigins prog (← get).vars
  let es := es.map shownPointer
  let held := es.map fun e => ((exprTyAt prog env e).map pointedParts).getD []
  if held.all (·.isEmpty) then return
  let reached := (es.zip held).flatMap fun (e, ps) =>
    ((exprAt prog env e).map (·.origin.places)).getD [] |>.map ((PointerKind.reading, ·)) |>.append ps
  checkExclusive (← reached.mapM fun (k, p) => do
    pure { conv := if k == .changing then .mutable else .read, place := p.place, places := [p.place],
           shapes := [← placeShape prog p.place] })

/-- Checks what `print`, or `String` when `construct`, does once its
arguments `args` are evaluated, given the changes `ks` recorded when each
was (`finishPrint`). The holes of a t-string are written one by one, so a view
among them clashes with none of the others. -/
def finishText (prog : Program) (construct : Bool) (args : List Expr) (ks : List Nat) :
    CheckM Unit := do
  checkViewAccess prog (args.zipIdx.filterMap fun (e, i) => if isHole args i then none else some e)
  checkPointerAccess prog args
  checkLayout prog construct args
  finishPrint prog args ks
  let env := scopeOrigins prog (← get).vars
  for e in args do
    if let some t := exprTyAt prog env e then reachThrough prog t e

/-- Both `String` and `print` borrow the values of a writable argument
pack. All arguments are evaluated before reading their places. An error that `check` marks as one of
an argument's own expression comes at once (`deferList?`). A `String` of
anything but a literal is written (`InstEvent.text`). -/
def checkWriting (prog : Program) (f : Name) (args : List Expr)
    (typing : CheckM Unit) (check : CheckM (List Nat)) : CheckM Ty := do
  operation (deferList? f false (some fun _ => pure ()) typing check) (finishText prog (f == "String") args)
  if f == "print" then recordPrint
  if f == "String" && !(args matches [] | [.str _]) && (← get).phase == .inst then instRecord .text
  pure (if f == "String" then .string else .noneType)

/-- Records a write of the values `args` to the writer `w`. A value is a text, and a descriptor calls
C's `write` for it. But a struct writes itself, outside a t-string, so what it calls says whether it
writes a text (`InstEvent.sends`). -/
def recordWrite (prog : Program) (w : Expr) (args : List Expr) : CheckM Unit := do
  let to ← operandTy.argumentTy prog w
  let sent := to.any (isDescriptorTy prog)
  unless sent || to == some .string || to == some (.struct writerName) do return
  let writers ← args.mapM fun e => do
    match ← operandTy.argumentTy prog e with
    | some t@(.struct _) => pure (writtenStructs prog t).head?
    | _ => pure none
  if (splitLayout args).1.isSome || writers.contains none then instRecord (if sent then sendingCall else .text)
  else if sent then writers.reduceOption.forM fun s => instRecord (.sends (methodCallee s writeMethod))

/-- Checks a write of the values `args` to the writer `w` by the callee `f`
(`writesText`), given `typing` and `check`, which check the values as those of
`checkWriting`. The writer is taken `mut`, so nothing that is written may be a
part of it (#2056), but `x.write_to(w)` copies an `x` that is passed by value. `write` of a String has two overloads, and one that takes
none of the values, or a value with no type, is no matching method. -/
def checkWriter (prog : Program) (f : Name) (w : Expr) (args : List Expr) (typing : CheckM Unit)
    (check : CheckM (List Nat)) : CheckM Ty := do
  let direct := f == stringWrite && (← operandTy.argumentTy prog w) == some .string
  let fit := if direct then Fit.overload "write" else .call
  let check := do
    let ks ← tryCatch check fun e =>
      throw (if e matches .notPrintable _ || direct && e matches .typeMismatch .unknown .unknown then fit.misfit e else e)
    match w with
    | .place p | .withDrops (.place p) .. => do
      discard (readPassed prog f p)
      requireMutableArg prog p fit
    | _ => throw (fit.misfit (temporaryPassedMut f))
    let taken (e : Expr) : CheckM Ty := do
      if f == stringWritePart then pure ((← operandTy.argumentTy prog e).getD .unknown) else pure .unknown
    let params := ⟨.mutable, "self", .struct writerName⟩ :: (← args.mapM taken).map (⟨.read, "value", ·⟩)
    checkExclusive (← locationArgs prog params (w :: args))
    pure ks
  let r ← checkWriting prog f args typing check
  if (← get).phase == .inst then recordWrite prog w args
  match w with
  | .place p | .withDrops (.place p) .. => changePlace prog p
  | _ => pure ()
  pure r

/-- A valid integer subscript is still ambiguous without a unit. A
non-integer argument does not fit the getter in the first place. -/
def stringIndexError (prog : Program) (i : Expr) : CheckM CheckError := do
  pure (if (← operandTy.argumentTy prog i) == some .int then .ambiguousStringIndex
    else .noMatchingMethod "__getitem__")

/-- The error of the index `i` of a tuple, which is no integer known when
the program is compiled (#1332): a value of another type than `Int`, or
one that the program computes as it runs, whose name the error gives. -/
def tupleIndexError (prog : Program) (i : Expr) : CheckM CheckError := do
  match literalNumTy? i <|> (← operandTy.argumentTy prog i) with
  | some (.num (.int _)) | none =>
    pure (.valueAsType (match i with | .place p => (splitPlace p).1 | _ => ""))
  | some t@(.num _) => pure (.violatedConstraint t "__mlir_index__")
  | some t => pure (.typeMismatch .int t)

/-- A subscript used as a place faces the same ambiguity as a read.
Type its index before reporting the ambiguity. The index of a tuple that
is left a subscript is no constant (`tupleIndexError`). -/
def checkSubscriptType (prog : Program) (t : Ty) (i : Expr) (typing : CheckM Ty) :
    CheckM Unit := do
  if t matches .string | .str _ then rejectAfter (discard typing) (← stringIndexError prog i)
  else if isTupleTy t then rejectAfter (discard typing) (← tupleIndexError prog i)
  else discard (lift (elementOf prog t))

/-- The String methods without a valid signature. A member that the type
lacks is an error before any argument is read. Otherwise resolve the names
of the receiver and arguments before deciding which positional access
was requested. Both reads and writes of contiguous slices require a
choice of unit. That ambiguity precedes the conversion of a literal
bound to an optional integer. A strided slice fits no getter. A
writer of text whose arguments do not fit takes one list or array to
`join`, or values that can be written to `format`; `None` is a value
that cannot be written. -/
def rejectStringMethod (prog : Program) (f : Name) (args : List Expr)
    (typing : CheckM Unit) (err : CheckError) : CheckM Ty := do
  let some m := stringMethod f | throw err
  if (misbinding? m).isSome || err matches .noMatchingMethod _ then
    inTypePhase typing
    throw ((misbinding? m).elim err (·.error))
  if let (some w, _ :: actual) := (textWriterBase m, args) then
    -- `None`, alone or in a list literal, is a value that cannot be written.
    let noneIn : Expr → CheckM Bool
      | .list _ es => es.anyM noneValue
      | e => noneValue e
    unless (← actual.anyM noneIn) do inTypePhase typing
    if w == "join" then
      if actual.length != 1 then throw (.arityMismatch w 1 actual.length)
      throw (.typeMismatch .unknown .unknown)
    for e in actual do
      if let some t ← operandTy.argumentTy prog e then
        unless printable prog t do throw (.notPrintable t)
    throw (.notPrintable .noneType)
  let literal := stringLiteralCall f
  let lacked := !(if literal then literalHasMember m else stringHasMember m)
  if lacked && m != "__getitem__" && m.all (fun c => c.isAlphanum || c == '_') then
    if let some receiver := args.head? then discard (operandTy.argumentTy prog receiver)
    throw (.unknownAttribute (if literal then "StringLiteral" else "String") m)
  inTypePhase typing
  if literal && lacked then throw (.unknownAttribute "StringLiteral" m)
  if let some why := calledValue? literal m then throw why
  let _ :: actual := args | throw err
  if m == "__len__" then
    if actual.isEmpty then throw .ambiguousStringLength
    throw (.arityMismatch m 0 actual.length)
  if m == "__getitem__" then
    let [i] := actual | throw (.noMatchingMethod m)
    throw (← stringIndexError prog i)
  if let some slice := sliced m then
    if slice.strided then throw (.noMatchingMethod (getterName m))
    if let some bad ← sliceMisfit .string (operandTy.argumentTy prog) m actual then
      if bad matches .noMatchingInit _ then throw .ambiguousStringSlice
      throw bad
    let parts := actual.take slice.written.length
    if !(← parts.allM fun e => do
        pure ((← operandTy.argumentTy prog e) matches
          some .int | some .noneType | some (.struct "Optional[Int]"))) then
      throw (.noMatchingMethod (getterName m))
    throw .ambiguousStringSlice
  throw (.unknownAttribute "String" m)

end MojoGrimoire.Check
