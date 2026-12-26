import MojoGrimoire.Check.CallPlan
import MojoGrimoire.Check.LiteralConvert
import MojoGrimoire.Check.Constructed
import MojoGrimoire.Check.Subscript
import MojoGrimoire.Check.Target
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.PointerCalls
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.Exit
import MojoGrimoire.Check.ViewAccess

/-!
The values that statements use: an expression's type as a value, a value
that `print` writes, a value that initializes a variable, a place assigned
to or a function's result, and the value of `return e`.
`MojoGrimoire.Check.Stmt` checks the statements that use them.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of the expression `e`, used as a value. -/
def checkExpr (prog : Program) (e : Expr) : CheckM Ty := checkExprAs prog false e

/-- The error of printing a list literal whose first element names a type, which
is no value of a list: of a generic type without its parameters it is known that
it cannot be printed (#1597). -/
def printedNames? : Expr → Option CheckError
  | .list _ (.call f [] :: _) =>
    if (openTypeValue? (.struct f)).isSome then some (.notPrintable (.struct f))
    else if (typeValue? f).isSome then some (.typeMismatch .unknown (.struct f)) else none
  | _ => none

/-- Checks a value printed by `print`: a string literal, or a value that
`print` can write. `print` reads a place by reference, so it copies
nothing, and a call that returns a reference gives the value it points
to, uncopied. What stands in the hole of a t-string (`hole`) is an argument
of its initializer (#1820), and no name of a type (`typeAsValue`). -/
def checkPrintArg (prog : Program) (e : Expr) (hole := false) : CheckM Unit :=
  match e with
  | .str _ => pure ()
  | .withDrops (inner@(.list ..)) _ _ _ => checkPrintArg prog inner hole
  | e =>
    if let some err := printedNames? e then throw err else
    let open_ := unresolvedPrint e && !(hole && e matches .list (.struct "$unresolvedMethod") _)
    if open_ || !hole && unsettled e then throw (if hole then .noMatchingInit .unknown else .typeMismatch .unknown .unknown) else do
    let t ← match e with
      | .place p => do checkIndices prog p; readPlace prog p
      | e => checkExprAs prog true e true
    if let some e := if hole then openNameError? t else none then throw e
    if hole then if let .struct s := t then if let some x := typeValue? s then throw (.typeAsValue x)
    unless printable prog t do throw (if hole then .noMatchingInit t else .notPrintable t)
    checkWriters prog t

/-- Checks the `sep` or the `end` that `print` takes, which a method of a value named
without a call does not fit (`referenceError?`). -/
def checkBetween (prog : Program) (e : Expr) : CheckM Unit := do
  if let .funRef f := e then
    if (referenceError? f).isSome then throw (.typeMismatch .string .unknown)
  discard (checkExprAs prog true e true)

/-- Types the own expression of the argument `e`, which the compiler types
before it checks the call's misfit (#89): a call by reference, as
`misfitFirst` checks it before the copy of what it returns, and any other
argument, or the getter of a subscript read late (`typeArg`), as its own
expression (`ownArgs`), but a place through a struct's
getter, which the model types only as a call (`throughGetter`, #198).
A range element and its integer lanes still type their own indices.
A place whose subscript has a setter and no getter is `missingMethod` of
its getter, before its index and the arguments after it (`rejectSetterOnly`,
#298). -/
def argOwn (prog : Program) : Expr → CheckM Unit
  | e@(.call f _) => if lateGetter prog f then ownArgs prog [e] else discard (checkExprAs prog true e)
  | e@(.method ..) => discard (checkExprAs prog true e)
  | .place p => do
    rejectSetterOnly prog p
    if !(← throughGetter prog p) || (← rangeIndexed prog p) then ownArgs prog [.place p]
    else rejectHiddenBase prog p
  | e => ownArgs prog [e]

/-- Rejects a subscript read late (`lateGetter`) in a t-string among the arguments `args` of
`print`, when it raises and nothing may raise there. A t-string is made where it stands, so that
only what is wrong before the subscript, or in it, comes first (#1595). -/
def rejectRaisingHole (prog : Program) (args : List Expr) : CheckM Unit := do
  if (← get).raises then return
  let raising (e : Expr) : Bool := match e with
    | .call f _ | .withDrops (.call f _) .. => lateGetter prog f && (findCallee prog f).any (·.raises)
    | _ => false
  let some i := args.zipIdx.findIdx? fun (e, i) => isHole args i && raising e | return
  (args.take (i + 1)).forM fun e => unless unsettled e do argOwn prog e
  throw .raisingCall

/-- Types the own expression of the value `e`, which the compiler types
before it converts `e` to the type expected (#96 part 11): a literal with
no type expected in full, since its own elements give its type, a call by
reference, a subscript read late included, since it is read at once here,
as it is in a literal that has a type, and any other value as an argument
(`argOwn`). -/
def valueOwn (prog : Program) : Expr → CheckM Unit
  | e@(.list .unknown _) => do let _ ← checkExpr prog e
  | e@(.call ..) => discard (checkExprAs prog true e)
  | .list _ es => ownArgs prog es true
  | .funRef _ => pure ()
  | e => argOwn prog e

/-- Checks the value `e` that initializes a value of the type `t`, given
`value`, which checks it and gives its type. The elements of a literal are first
typed and converted in order (`convertLiteral`, #1397); one that does not
convert is the error. When they all convert, a literal with no type
expected, where `t` is not a list or an array, fits no initializer of `t`: Mojo calls
`t`'s initializer with the elements, which none takes (#46). A literal of
any length but 1 where an `Int` is expected initializes it, and fits no
initializer (`rejectIntLiteral`, #153, #154). In both, the elements' own
expressions are typed first (`ownArgs`, #96 part 11). -/
def checkInitValue (prog : Program) (t : Ty) (e : Expr) (value : CheckM Ty) : CheckM Unit := do
  convertLiteral prog t e
  if let some es := wrongIntLiteral e then
    typedFirst (ownArgs prog es true) <| copyLast do
      rejectIntElems prog (.init t) es (fun p _ => typePlace prog p) (fun a _ => checkExpr prog a)
    return
  if let .list .unknown es := e then
    unless t matches .list _ | .array .. do
      rejectAfter (ownArgs prog es) (CheckError.noMatchingInit t)
  withStanding (standingLiteral e) <| typedFirst (valueOwn prog e) do
    tryCatch (misfitFirst e .call t fun r => if r then checkExprAs prog true e else valueAt prog t e value)
      fun
        | .typeMismatch expected actual => throw (misfitOf e expected actual)
        | err => throw err
  convertPointer prog t e

/-- The type of the value of `return e`: a variable is copied, one that the
function owns as much as any other, so its type must be implicitly copyable
(`return x^` moves it, #1592); any other expression is checked as usual. -/
def checkReturnValue (prog : Program) : Expr → CheckM Ty
  | .place (.var x) => copyPlace prog (.var x)
  | e => checkExpr prog e

end MojoGrimoire.Check
