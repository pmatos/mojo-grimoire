import MojoGrimoire.Check.Change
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

With one argument, `List[u](e)` copies the elements of a list or an array
of `u`, which can be copied (#103): `e` is passed by `ref`, as `len` takes
its list, and a mutable place passed so may be changed. `List[u](range(…))`,
when neither the program nor a variable in scope is named `range`, takes
one to three `Int`s, read as `read` arguments, and needs `u` to be `Int`;
any misfit is `noMatchingInit` (#121). Its errors come in the compiler's
order of passes: typing errors in any argument first, then the misfits of
`range`, then uses of uninitialized or invalidated values, then the
instantiation errors: a constant index out of an array's or an `Int`'s
range, in the order of the arguments, then a literal of `Int`s of the
wrong length, then a negative constant index of a `List`, which fails as a
call does. Between a literal and a constant index into an array the
compiler's order depends on the optimization level and is left undefined
(#331); the model follows `-O3`'s, which reports the index first whichever
of the two is written first (#339). Elsewhere a call of `range` produces
its own value (#239). A quoted literal is a value of its own literal
type, which converts to a `String` (#238).

An argument that does not fit is reported here, with the rules of literals,
of `List[u](…)` and of its `range` argument; the elements of some literals
are checked as `MojoGrimoire.Check.Elems` says, and the arguments of `range`
as `MojoGrimoire.Check.Range` says.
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

mutual
/-- Whether a collection argument reaches conversion in an `extend`
overload (#1415). The list overload allows function widening at any
depth. The array-to-span overload ignores names alone. Neither converts
a collection whose element types differ. -/
def extendShape (widen : Bool) : Ty → Ty → Bool
  | .list a, .list b => extendShape widen a b
  | .array a n, .array b m => n == m && extendShape widen a b
  | .fn ps a x, .fn qs b y =>
    (x == y || (widen && y)) && extendParams widen ps qs && extendShape widen a b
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
  | .init (.struct s), _ => .noMatchingInit (.struct (baseName s))
  | .init t, _ => .noMatchingInit t
  | .overload m, .typeMismatch t u =>
    if extendConversion m t u then .typeMismatch t u else .noMatchingMethod (listMethodName m)
  | .overload m, _ => .noMatchingMethod (listMethodName m)

/-- The fit of a call of the method `m` on a value of the type `t`. -/
def callFit (t : Ty) (m : Name) : Fit :=
  if overloaded t m then .overload (getterName m)
  else if m == "__getitem__" && (rangeType? t).isSome then .index else .call

/-- The misfit of a call of `callee` of fit `fit` with `m` arguments to
`n` parameters, when they differ. -/
def arityMisfit (fit : Fit) (callee : Name) (n m : Nat) : Option CheckError :=
  if n == m then none else some (fit.misfit (CheckError.arityMismatch callee n m))

/-- The callee that the elements of an array literal with no written type
are checked for, as arguments of its initializer. It is no identifier, so
no function, method or struct of a program has it. -/
def literalCallee : Name := "[]"

/-- A function's name could convert to the parameter type, but a value
of its type cannot. Nested renaming, widening a convention and adding
`raises` all fail after candidate selection (#1398, #1413). -/
def lateFnConversion (expected actual : Ty) : Bool :=
  !fnConverts actual expected && nameConverts actual expected

/-- Whether an argument of the type `actual` is an index, where an `Int` is
expected, of a list, an array or a range, but a number of no integer type. The
compiler takes a number of any type there, and finds that this one is no
index once it builds the function (#1028). -/
def numberIndex (fit : Fit) (expected actual : Ty) : Bool :=
  expected == .int && actual.isNum && !(actual matches .num (.int _)) &&
    fit matches .index | .overload "__getitem__" | .overload "__setitem__"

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
def expectBound (fit : Fit) (expected actual : Ty) : CheckM Unit :=
  unless sameShape actual expected (bound := true) do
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

/-- Rejects unless the place `p` may be changed: not through `q^`. It
reports the error that `fit` gives when `p` is an argument. -/
def requireMutable (p : Place) (fit : Fit := .call) : CheckM Unit := do
  let v ← lookup (splitPlace p).1
  unless v.access.canChange && !throughTransfer p do
    throw (fit.misfit (CheckError.immutablePlace p))

/-- A mutable argument needs a writable origin. A range element has
none. For an integer lane, match the argument type before checking
the origin that receives the write-back. -/
def requireMutableArg (prog : Program) (p : Place) (fit : Fit)
    (laneType : CheckM Unit := pure ()) : CheckM Unit := do
  let base ← rangeIndexBase prog p
  if base.all (·.isNum) then laneType
  if base.isSome then throw (fit.misfit (.immutablePlace p))
  requireMutable p fit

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

/-- The element type of a literal of `n` elements that has the expected type
`t`, which a call of fit `fit` initializes or converts it to. It rejects a
`t` that is not a list or an array of a valid type, as `valueAsType` when
a variable hides a name in it, as `unknownVariable` when it names a struct
that the program does not declare, and an array of another size. -/
def literalElem (prog : Program) (fit : Fit) (t : Ty) (n : Nat) : CheckM Ty := do
  let .ok u := elemOf t | throw (typeError prog t)
  unless declarableTy prog u do throw (typeError prog t)
  if let .array _ k := t then
    unless k == n do throw (fit.misfit (CheckError.typeMismatch t (.array u n)))
  pure u

/-- Rejects unless a value of the type `t` is a source that `List[u](e)`
copies, through the initializer of `List` from any iterable: a list or an
array of `u`, which can be copied (#103), or a range of `u` (#239),
which only the instantiation rejects when its elements are no integers. Anything else fits no
initializer of `List[u]`. -/
def iterableFits (prog : Program) (u t : Ty) (misfit : CheckError) : CheckM Unit := do
  if (rangeType? t).any (·.elem == u) then
    if u matches .num (.int _) then return
    return ← instThrow (.violatedConstraint u "List")
  if let .listIter elem k := t then
    if k != .consuming && elem == u && copyingOf prog u != .none then return
  unless (elemOf t).toOption == some u && copyingOf prog t != .none do
    throw misfit

/-- Whether the literal `e` with no type expected is empty, or its first
element is such a literal: passed to `len`, it has no type (#341). -/
def emptyFirst : Expr → Bool
  | .list .unknown [] => true
  | .list .unknown (e :: _) => emptyFirst e
  | _ => false

/-- Whether the literal `e` is empty, or holds an empty literal at any
depth of its literals: it has no type of its own (#341). -/
def holdsEmpty : Expr → Bool
  | .list _ [] => true
  | .list _ es => es.attach.any fun ⟨e, _⟩ => holdsEmpty e
  | _ => false

/-- The type of a literal `[e₁, …, eₙ]` with no type expected that is the
argument of `List[u](…)`, given the type of each element, with the places
it is read from and when it was checked: an array of the type of `e₁`. The
compiler infers that type while it looks for an initializer, so a literal
with no elements, or an element whose type differs from the first, also
inside a nested literal, fits no initializer of `List[u]` (#103). A call
returning nothing has the valid element type `None`. Literal elements
give `String`, whatever their text (`textual`, #238). For `[g()]` with
such a call, `iterableFits` rejects the resulting array as a source of
`List[Int]` (#141).
The elements `es` are read like call arguments: a nested literal reads
its places after the later elements are evaluated, but before a direct
transfer among them moves a place (#759). -/
def iterableLiteralTy (prog : Program) (misfit : CheckError) (es : List Expr) (ts : List (Ty × List Place × Nat)) :
    CheckM Ty := do
  let some (t, _) := ts.head? | throw misfit
  let t := textual t
  unless declarableTy prog t do throw (typeError prog (.array t ts.length))
  unless ts.all (textual ·.1 == t) do throw misfit
  recheckArgs prog es (ts.map (·.2))
  pure (.array t ts.length)

/-- Whether the expression `e` is a call or a method call, also one with
releases around it (`withDrops`). -/
def callForm : Expr → Bool
  | .call .. | .method .. => true
  | .withDrops e _ _ _ => callForm e
  | _ => false

/-- What reading the arguments of the standard library's `range` finds of
the instantiation phase's errors, which the model reports in this order
(#121, #331, #339):
`index`, the first constant index out of an array's or an `Int`'s range;
`literal`, a nested literal of `Int`s of the wrong length, which fails when
the call is instantiated. `reads` gives the late locations of each operand
read without an error, with its mark. Literal elements keep their own
places in that order. -/
structure RangeArgs where
  literal : Bool := false
  index : Option CheckError := none
  reads : List (List Place × Nat) := []

/-- What the arguments `r` and then `s` find. -/
def RangeArgs.append (r s : RangeArgs) : RangeArgs :=
  ⟨r.literal || s.literal, r.index <|> s.index, r.reads ++ s.reads⟩

/-- The bounds of a constant index are checked at instantiation. An
array or integer has a fixed length. A negative list index fails as a
call does. A range computes an element without accessing storage, so
even a negative index is valid (#239). -/
def checkConstantIndex (prog : Program) (p : Place) (i : Expr) (base : Option Ty) : CheckM Unit := do
  if (base.bind rangeType?).isSome then return
  let some k := (constInt i).map wrap | return
  let t ← base.elim (placeTy prog p) pure
  let n := fixedLength t
  if k < 0 then
    let err := CheckError.negativeIndex (.index p i)
    if n.isSome then instThrow err else instRecord (.fail err)
  if let some n := n then
    if n ≤ k then instThrow (CheckError.constantIndexOutOfBounds (.index p i))

/-- The elements of a literal `[e₁, …, eₙ]`, `n ≠ 1`, typed `Int`, as
inference types one where an `Int` is expected (#153, #154). -/
def wrongIntLiteral : Expr → Option (List Expr)
  | .list .int es => if es.length == 1 then none else some es
  | _ => none

/-- Rejects a `wrongIntLiteral` as a call of fit `fit` reports it. The
compiler types its elements before it reads any: `misfit` types each in
the type phase (`inTypePhase`), and gives the type of the first that is no `Int`, nor
such a literal of `Int`s, a type mismatch. Otherwise, in the state it
started from, `reads` reads them, and the compiler then fails SIMD's
constraint of one element, `noMatchingInit`: by an initializer of `t` of
`t`, and else of `Int`, also for a method or an operator with several
overloads, since the literal fits the one that takes an `Int` and fails
only once it is chosen (#169). That failure is instantiation's, which
the type phase skips: there the literal passes once its elements are
read. -/
def rejectIntLiteral (prog : Program) (fit : Fit) (misfit : CheckM (Option Ty))
    (reads : CheckM (List (List Place × Nat))) : CheckM Unit := do
  let s ← get
  if let some u ← misfit then throw (fit.misfit (CheckError.typeMismatch .int u))
  set s
  recheckLocs prog (← reads)
  instThrow (if fit matches .overload _ then CheckError.noMatchingInit .int
    else fit.misfit (CheckError.noMatchingInit .int))

end MojoGrimoire.Check
