import MojoGrimoire.Core.ViewedLiterals
import MojoGrimoire.Core.AnyTrait
import MojoGrimoire.Check.Change
import MojoGrimoire.Check.Params
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.FnTypes

/-!
How a call reports an argument that does not fit its parameter (#46).

A function or a method reports the misfit itself: a type mismatch, a wrong
number of arguments, or a place that may not change passed `mut`, which a
temporary passed `mut` is too (#81). An initializer reports every misfit as
`noMatchingInit` of its type, since the compiler tries each initializer
and reports only that none fits: a construction `S(…)`, a literal that
initializes the list or array expected where it stands once each of its
elements converts to the list's elements (an element that does not is a
type mismatch, `MojoGrimoire.Check.LiteralConvert`), and `List[u](e)`
from a source that is not a list or an array of `u` that can be copied,
or from `range(…)` with arguments that fit no form of `range` (#121). A
literal passed to a function or a method is converted to its parameter's
type, and the compiler reports one that does not fit, also inside it, as a
type mismatch; a literal with no type that is or holds an empty literal
fits no type but a list or an array (#341). A literal with no expected type takes the type of its
elements, and an element that differs from the first is a type mismatch
too. A literal of type `Int`, which inference keeps only for `[e]` of one
`Int` element made of literals and operators, or passed `mut` or `ref`,
has the type of `e` (#103); passed so, what `e` is read from is read late,
as an operand. One of any other length where an `Int` is expected fits
nowhere (`rejectIntLiteral`, #153, #154): an element that is no `Int` fits
no initializer, or is a type mismatch where the literal is converted; else
it is `noMatchingInit` once its elements are read. A method or an
operator with several overloads reports every misfit as
`noMatchingMethod`, a wrong number of arguments included
(`MojoGrimoire.Check.Methods`). A collection that reaches conversion
after selection of an `extend` overload gives `typeMismatch` instead
(`extendConversion`).

An argument that does not fit is reported here. The rules of literals, of
`List[u](…)` and of its `range` argument are in
`MojoGrimoire.Check.LiteralFit`; the elements of some literals are checked
as `MojoGrimoire.Check.Elems` says, and the arguments of `range` as
`MojoGrimoire.Check.Range` says.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a call reports an argument that does not fit its parameter: a
function or a method by the error itself, an initializer of the type `t`
by `noMatchingInit t`, whatever the misfit, and the method or operator
`m` with several overloads by `noMatchingMethod` with the original
name of `m` (#88, #907), unless conversion fails after selection (#1415).
The subscript of a range is reported as a call. -/
inductive Fit where
  | call
  | index
  | init (t : Ty)
  | overload (m : Name)
  | bound

mutual
/-- Whether a collection argument reaches conversion in an `extend`
overload (#1415). The list overload allows function widening at any
depth. The array-to-span overload ignores names alone. Neither converts
a collection whose element types differ. -/
def extendShape (widen : Bool) : Ty → Ty → Bool
  | .list a, .list b => extendShape widen a b
  | .array a n, .array b m => n == m && extendShape widen a b
  | .fn ps a x, .fn qs b y =>
    (x == y && extendParams widen ps qs || widen && x == .plain && y == .mayRaise && extendParams widen ps qs.unraised) &&
      extendShape widen a b
  | a, b => a == b

/-- Compare function parameters in the source and target of `extend`
in order, ignoring names. Only the list overload permits changing a
read convention to `mut` or `var`. -/
def extendParams (widen : Bool) : FnParams → FnParams → Bool
  | .nil, .nil => true
  | .cons _ c a ps, .cons _ d b qs =>
    (if widen then convAccepts c d else c == d) &&
      extendShape widen a b && extendParams widen ps qs
  | _, _ => false
end

/-- A mismatch of collection types after `extend` has selected the
list or span overload. A scalar mismatch rules out the candidate. -/
def extendConversion (m : Name) (expected actual : Ty) : Bool :=
  listMethodName m == "extend" && (actual matches .list _ | .array ..) &&
    extendShape (m == "extend") actual expected

/-- The error that a call of fit `fit` reports for the misfit `e`. -/
def Fit.misfit : Fit → CheckError → CheckError
  | .call, e | .index, e => e
  | .bound, .immutablePlace _ => .typeMismatch .unknown .unknown
  | .bound, e => e
  | .init (.struct s), _ => .noMatchingInit (.struct (baseName s))
  -- What an optional value holds is converted before its initializer takes it.
  | .init (.list (.listIter _ (.held ..))), .typeMismatch t u => .typeMismatch t u
  | .init t, _ => .noMatchingInit t
  | .overload m, .typeMismatch t u =>
    if extendConversion m t u then .typeMismatch t u else .noMatchingMethod (listMethodName m)
  | .overload m, _ => .noMatchingMethod (listMethodName m)

/-- The fit of a call of the method `m` on a value of the type `t`. -/
def callFit (t : Ty) (m : Name) : Fit :=
  if overloaded t m then .overload (getterName m)
  else if m == "__getitem__" && (rangeType? t).isSome || m == "__add__" && isPointer t ||
    m == "unsafe_get" && t matches .listIter _ (.view _) then .index else .call

/-- The fit of a call of the callee `f` when it names a method of a struct (`callFit`). -/
def calleeFit (f : Name) : Fit :=
  match calleeMethod f with
  | some (s, m, _) => if overloaded (.struct s) m then .overload m else .call
  | none => .call

/-- The misfit of a call of `callee` of fit `fit` with `m` arguments to
`n` parameters, when they differ. -/
def arityMisfit (fit : Fit) (callee : Name) (n m : Nat) : Option CheckError :=
  if n == m then none else some (fit.misfit (CheckError.arityMismatch callee n m))

/-- The callee that the elements of an array literal with no written type
are checked for, as arguments of its initializer. It is no identifier, so
no function, method or struct of a program has it. -/
def literalCallee : Name := "[]"

/-- The parameters that the elements `es` of a literal are passed to: each
takes its element, of the type `u`, by value. -/
def elemParams (u : Ty) (es : List Expr) : List Param := es.map fun _ => ⟨.owned, "value", u⟩

/-- A function's name could convert to the parameter type, but a value
of its type cannot. Nested renaming, widening a convention and adding
`raises` all fail after candidate selection (#1398, #1413). -/
def lateFnConversion (expected actual : Ty) : Bool :=
  !fnConverts actual expected && nameConverts actual expected

/-- Whether an argument of the type `actual` is an index, where an `Int` is
expected, of a list, an array or a range, or the offset of a pointer, but a number of no integer type
or a vector of several lanes. The compiler takes any of these there, and finds that it is no
index once it builds the function (#1028). -/
def numberIndex (fit : Fit) (expected actual : Ty) : Bool :=
  expected == .int && actual.vector?.isSome && !(actual matches .num (.int _)) &&
    fit matches .index | .overload "__getitem__" | .overload "__setitem__" | .overload "unsafe_offset"

/-- Rejects unless the type of an argument, `actual`, is its parameter's,
`expected`, or converts to it (`converts`), by the error that `fit`
reports. The compiler chooses a candidate before it converts a function
value that only a name could convert (`lateFnConversion`), and then fails
("function type conversions between closures not supported yet", #932,
#1398): that is `typeMismatch` whatever the call, and it comes as an
implicit copy does, after every argument's misfit (`copyTier`), so it
passes while copies are not checked. -/
def expectArg (fit : Fit) (expected actual : Ty) : CheckM Unit :=
  if numberIndex fit expected actual then instThrow (.violatedConstraint actual "__mlir_index__")
  else unless expected == actual || converts actual expected do
    if nameConverts actual expected then
      if (← get).copyChecks then throw (CheckError.typeMismatch expected actual)
    else throw (fit.misfit (CheckError.typeMismatch expected actual))

/-- Rejects unless a place of type `actual` may be bound to a `ref` or
`mut` parameter of type `expected`: the same type, but for the names of
the parameters of functions in it, at any depth (`sameShape`), which the
compiler binds with no conversion (#1398). Otherwise, only a widening
that would fit a function name can reach candidate selection. It fails
after selection just as for a value (#1413). A literal does not convert
to the `String` that a reference would need (#238). -/
def expectBound (prog : Program) (fit : Fit) (expected actual : Ty) : CheckM Unit :=
  unless sameShape actual expected (bound := true) ||
      (openTrait? expected).any (conformsTo prog actual) do
    if actual matches .str _ then throw (fit.misfit (CheckError.typeMismatch expected actual))
    expectArg fit expected actual

/-- Whether the parameter `prm` of `callee` takes only a value of a
literal type (`StringOp.literalParam`, #238). So does a literal's
`__add__` called by name, whose single candidate adds a literal; only
the operator `+` also takes a String. -/
def literalOnly (callee : Name) (prm : Param) : Bool :=
  (stringOp callee).any fun op => op.literalParam prm.name ||
    op matches .add && stringLiteralCall callee && !literalOperatorCall callee

/-- The type `t` of an argument for the parameter `prm` of `callee`,
which must be a literal type where the callee takes only a literal
(`literalOnly`). -/
def staticArg (callee : Name) (prm : Param) (t : Ty) : CheckM Ty := do
  if literalOnly callee prm && !(t matches .str _) then
    throw (CheckError.typeMismatch prm.ty t)
  pure t

/-- Whether the variable `v` holds a view that may be assigned another one: every
view but one passed to a `read` or a `ref` parameter (`paramState`, #1225), or a
reference to such a parameter (`bindReference`). -/
def VarState.assignableView (v : VarState) : Bool :=
  match v.access with
  | .alias _ shapes _ _ =>
    isView v.ty && shapes != [(v.name, [])] && !shapes.contains (v.name, [.part refPart])
  | _ => false

/-- Rejects unless the place `p` may be changed: not through `q^`. It
reports the error that `fit` gives when `p` is an argument. -/
def requireMutable (p : Place) (fit : Fit := .call) : CheckM Unit := do
  let v ← lookup (splitPlace p).1
  unless v.access.canChange && !throughTransfer p do
    throw (fit.misfit (CheckError.immutablePlace p))

/-- An element of a range has no origin that can be written. For an integer lane, the type of the
argument, `laneType`, is matched first. -/
def requireLane (prog : Program) (p : Place) (fit : Fit) (laneType : CheckM Unit := pure ()) : CheckM Unit := do
  let base ← rangeIndexBase prog p
  if base.all (·.isNum) then laneType
  if base.isSome then throw (fit.misfit (.immutablePlace p))

/-- A mutable argument needs a writable origin (`requireLane`). -/
def requireMutableArg (prog : Program) (p : Place) (fit : Fit) : CheckM Unit := do
  requireLane prog p fit
  requireMutable p fit

/-- Rejects unless the place `p` may be passed to a `mut` parameter of the type `t` of
`callee`. A variable that holds a view may be when it may be assigned another one,
whatever its elements allow (`VarState.assignableView`, #1225). `swap` leaves that to
the check of its two arguments, as a loop over `zip(s, s)` is checked by it. -/
def requirePassedMut (prog : Program) (callee : Name) (t : Ty) (p : Place) (fit : Fit) :
    CheckM Unit := do
  let v ← lookup (splitPlace p).1
  if isView t && p matches .var _ && !callee.startsWith "$swap[" then
    unless v.assignableView do throw (fit.misfit (.immutablePlace p))
  else requireMutableArg prog p fit

/-- The error for a temporary passed `mut` to `callee`: a value that may
not change, as the compiler reports it, whether a literal, a call's
result, a construction, an operation or a transfer (#81). A temporary has
no place, so the error names the place `callee`, as `checkArg` does for
a returned reference that has no origin to name. -/
def temporaryPassedMut (callee : Name) : CheckError :=
  .immutablePlace (.var callee)

/-- Rejects a value that is not a place passed to a parameter of convention
`c`, of a call of `callee` of fit `fit`: it may not be passed `out`, nor
`mut` (`temporaryPassedMut`). A `deinit` parameter takes it as a `var`
one does. -/
def passValue (fit : Fit) (callee : Name) (c : Conv) : CheckM Unit := do
  if c == .out then throw (CheckError.invalidConvention callee)
  if c == .mutable then throw (fit.misfit (temporaryPassedMut callee))

/-- The error for a value `e` passed `mut` to `callee`, of a call of fit
`fit`: `temporaryPassedMut`, but `notAList` for a subscript of a struct
that Mojo reads late whose receiver is no place, which `lateMutArg` does
not take (#198, #1582). -/
def notPlaceError (prog : Program) (fit : Fit) (callee : Name) (e : Expr) : CheckError :=
  fit.misfit <| match e with
  | .call g _ =>
    match calleeMethod g, lateGetter prog g with
    | some (s, _, _), true => .notAList (.struct s)
    | _, _ => temporaryPassedMut callee
  | _ => temporaryPassedMut callee

/-- Rejects a declared type that names no type of the program: `valueAsType`
when a variable hides a name in it (`MojoGrimoire.Core.hiddenTy`), and
`unknownVariable` when it names a struct that the program does not declare:
the type of a declared variable, before any other error of its declaration,
and of `List[u](…)`, before its arguments are checked, as the compiler does
(#193, #237). -/
def rejectTypeName (prog : Program) (t : Ty) : CheckM Unit := do
  if let some e := typeNameError prog t then throw e
  if holdsPointer t then rejectOriginNames prog t

/-- In a type-shaped expression such as `List[Int]`, a variable
named `List`, even a loop counter, makes the application a subscript
(#232). Surface its index error before a binding or another argument's
conversion. -/
def rejectHiddenIndex (prog : Program) (t : Ty) : CheckM Unit := do
  unless t matches .list _ | .array .. do return
  let some err := typeNameError prog t | return
  if (← get).vars.any (fun v => bindsSourceName (typeName t) v.name) then throw err

/-- A subscript on a local `List` or `Array` can have the form of a
collection type. Its own index error precedes a call's misfit, even
when another index or field follows it. -/
def rejectHiddenBase (prog : Program) : Place → CheckM Unit
  | .index (.var _) (.list t []) => rejectHiddenIndex prog t
  | .index p _ | .field p _ | .transferred p => rejectHiddenBase prog p
  | _ => pure ()

end MojoGrimoire.Check
