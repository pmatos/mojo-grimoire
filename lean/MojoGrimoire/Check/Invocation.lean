import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.Printable

/-!
Shared checks at a call site, after resolving its name. A call may
supply its argument locations from the expressions or from a prepared
tree of the same expressions.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Argument locations, arity, exclusivity and result in evaluation
order. The String conversion to `Int` may raise, even on a known input.
Like any other call, it checks its arguments first. -/
def checkInvocation (prog : Program) (f : Name) (sig : Signature) (n : Nat)
    (typing : CheckM Unit) (locations : CheckM (List PassedLoc))
    (check : Fit → CheckM (List (List Place × Nat)))
    (finish : List (List Place × Nat) → CheckM Ty) : CheckM Ty := do
  let op := stringOp f
  let fit := if (findStruct prog f).isSome then Fit.init (.struct f)
    else if op matches some (.compare .eq) | some (.compare .ne) then .overload f
    else if stringLiteralCall f && op.any (·.overloaded) then .overload f else .call
  let locs ← locations
  let marks ← callOrder typing
    (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length n) locs (check fit)
  if op matches some .toInt then checkRaises true
  finish marks

/-- The result of a method of a literal: its copy is a literal of the
same text, and so is the sum of two literals (#238). -/
def literalResult (prog : Program) (f : Name) (sig : Signature) (args : List Expr) :
    CheckM Signature := do
  unless stringLiteralCall f do return sig
  match stringOp f, args with
  | some .copy, [r] =>
    if let some t@(.str _) ← operandTy prog r then return { sig with result := t }
  | some .add, [a, b] =>
    if let (some (.str x), some (.str y)) := (← operandTy prog a, ← operandTy prog b) then
      return { sig with result := .str (x ++ y) }
  | _, _ => pure ()
  return sig

/-- Whether `e` is `None`, the value, where no variable has that name. A
function returning a reference that returns it returns a value of type
`None`, which has no memory origin (#835). -/
def noneValue : Expr → CheckM Bool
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

/-- Both `String` and `print` borrow the values of a writable argument
pack. All arguments are evaluated before reading their places. -/
def checkWriting (prog : Program) (f : Name) (args : List Expr)
    (typing : CheckM Unit) (check : CheckM (List Nat)) : CheckM Ty := do
  let ks ← deferMatch? (some fun _ => pure ()) typing check
  finishPrint prog args ks
  pure (if f == "String" then .string else .noneType)

/-- A valid integer subscript is still ambiguous without a unit. A
non-integer argument does not fit the getter in the first place. -/
def stringIndexError (prog : Program) (i : Expr) : CheckM CheckError := do
  pure (if (← operandTy.argumentTy prog i) == some .int then .ambiguousStringIndex
    else .noMatchingMethod "__getitem__")

/-- A subscript used as a place faces the same ambiguity as a read.
Type its index before reporting the ambiguity. -/
def checkSubscriptType (prog : Program) (t : Ty) (i : Expr) (typing : CheckM Ty) :
    CheckM Unit := do
  if t == .string then rejectAfter (discard typing) (← stringIndexError prog i)
  else discard (lift (indexedOf t))

/-- The String methods without a valid signature. Resolve the names
of the receiver and arguments before deciding which positional access
was requested. Both reads and writes of contiguous slices require a
choice of unit. That ambiguity precedes the conversion of a literal
bound to an optional integer. A strided slice fits no getter. -/
def rejectStringMethod (prog : Program) (f : Name) (args : List Expr)
    (typing : CheckM Unit) (err : CheckError) : CheckM Ty := do
  let some m := stringMethod f | throw err
  inTypePhase typing
  if stringLiteralCall f && !literalHasMember m then throw (.unknownAttribute "StringLiteral" m)
  let _ :: actual := args | throw err
  if m == "__len__" then
    if actual.isEmpty then throw .ambiguousStringLength
    throw (.arityMismatch m 0 actual.length)
  if m == "__getitem__" then
    let [i] := actual | throw (.noMatchingMethod m)
    throw (← stringIndexError prog i)
  if let some slice := sliced m then
    if slice.strided then throw (.noMatchingMethod (getterName m))
    if let some bad ← sliceMisfit (operandTy.argumentTy prog) m actual then
      if bad matches .noMatchingInit _ then throw .ambiguousStringSlice
      throw bad
    let parts := actual.take slice.written.length
    if !(← parts.allM fun e => do
        pure ((← operandTy.argumentTy prog e) matches some .int | some .noneType)) then
      throw (.noMatchingMethod (getterName m))
    throw .ambiguousStringSlice
  throw (.unknownAttribute "String" m)

end MojoGrimoire.Check
