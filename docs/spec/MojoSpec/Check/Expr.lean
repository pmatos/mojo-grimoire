import VersoManual
import MojoGrimoire.Check.Expr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Expr`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Expressions and arguments: readable blocks" =>

:::moduleDocs
:::

The checking of expressions and of the arguments of calls.

An expression is checked from left to right, as Mojo evaluates it, and the
state follows: a transfer `p^` leaves `p` uninitialized for what comes
after it (`MojoGrimoire.Check.Transfer`). Before a field or a method, `p^`
borrows `p`, which must be whole and could be transferred, and cannot be
changed through it; a method whose `self` is `var` or `deinit` takes it,
once the arguments are read. A place passed as an argument is passed by its
parameter's convention (`passPlace`), and so is a call that returns a
reference and is a located operand (`MojoGrimoire.Check.locOf`), passed to
a `read`, `mut` or `ref` parameter or to `len`: it is not copied, and it
stands for its origins. The operands read late, and the places that a call
changes, are checked as `MojoGrimoire.Check.Change` says. An argument that
does not fit is reported as `MojoGrimoire.Check.Fit` says, which also gives
the rules of literals, of `List[u](…)` and of its `range` argument; the
elements of some literals are checked as `MojoGrimoire.Check.Elems` says,
and the arguments of `range` as `MojoGrimoire.Check.Range` says. The literal
accepted by `len` and its diagnostic order are described at `lenLiteral`.
`print`, used as a value, checks and marks its arguments as
`MojoGrimoire.Check.printable` says, and has type `None`. The temporary
expressions that the destruction of values adds fill and release their
hidden variables.

:::readable MojoGrimoire.Check.checkExprAs MojoGrimoire.Check.checkOperands MojoGrimoire.Check.typeArg MojoGrimoire.Check.typeArgs MojoGrimoire.Check.ownArgs MojoGrimoire.Check.literalElems MojoGrimoire.Check.lenLiteral MojoGrimoire.Check.lenFirst MojoGrimoire.Check.checkArgs MojoGrimoire.Check.checkArg MojoGrimoire.Check.checkIndices MojoGrimoire.Check.indicesOf MojoGrimoire.Check.checkIndex MojoGrimoire.Check.requireOwnOrigin MojoGrimoire.Check.typePlace
*Rule: expressions.* An expression is checked from left to right, and has a
type:

* a literal has its type, but a string literal is rejected outside
  `print`;
* the indices of a place are checked (`indicesOf`) as Mojo types
  the place, from its variable outward: each place that a subscript
  indexes is typed before its index, so that an unknown variable or
  field, or a type that cannot be indexed, comes before the index's
  error, and each index is checked once (`checkIndices`); a place
  through a struct's getter is not typed there, and keeps the index's
  error (`throughGetter`).
  A subscript of a struct that declares a setter but no getter gives
  `missingMethod` of its getter, or the error of its setter's signature,
  once its receiver is typed, before its index (`rejectMissingGetter`);
* $`p` is copied implicitly, or read by reference where its location is
  used (`usePlace`), $`p\,\hat{}` transferred, and
  $`p.\mathsf{copy}()` needs an initialized place of a copyable type,
  other than $`\mathsf{None}`, which has no `.copy()`, as
  `rejectNoneCopy` reports before anything else; a list or an array whose
  element type cannot be copied is `violatedConstraint`, at any depth of
  lists and arrays, and a struct that cannot be copied has no `.copy()`,
  `notCopyable`;
* $`f(e^*)` and $`p.m(e^*)` pass their arguments to the parameters of
  their signature, $`p` first, by the convention of the method's `self`,
  and have its result type; when $`f` names a struct, the call is an
  initializer, whose misfits are `noMatchingInit`; a method call is
  checked by `methodCall`, and the misfits of `pop`, which has several
  overloads, are `noMatchingMethod`; a receiver $`q\,\hat{}` of a method
  whose `self` is `var` or `deinit` is not copied: once the arguments are
  checked and read again, $`q` is transferred. When a variable in scope has the name
  $`f` and its type has no `__call__`, the call is rejected by
  `rejectCalledVar`, once its arguments are typed by `typeArgs`.
  A method call $`p.m(e^*)` takes its signature from `calledMethodSig`:
  when the receiver's type has no method $`m` but a field $`m`, it is a
  call of that field, rejected once its arguments are typed.
  A call of an overloaded name that no declaration fits is
  `noMatchingInit`, or `noMatchingMethod` for $`p.m(e^*)`, once its
  arguments are typed, so that an argument's own error comes first.
  A call resolves its callee's signature first, or, made by an operator,
  as its misfit (`resolveCallee`, `lateResolution`).
  The errors of a call come in Mojo's order (`callOrder`): each
  argument's own expression first, typed by `ownArgs`, a literal by its
  elements, then the number of arguments, each argument's type and
  mutability, the implicit copies, and last the exclusivity of the
  arguments passed by reference. An operand is typed without the
  releases around it, which come after it is evaluated (`typeArg`,
  `ownArgs`). An argument that the explicit form wrapped in the releases
  of a literal build is checked as the literal, and its releases once the
  arguments are read (`argChecked`, `checkArgLiteralDrops`).
  A call of a method callee $`S.m`, which inference makes of an operator
  or a call on a struct, passes its receiver as its
  first argument; one of an in-place method needs a receiver that may
  change, once its indices are typed (`typePlace`), before anything else
  (`requireInPlace`); one of a getter that a subscript makes has its index
  typed first (`typeFirst`), as any subscript's is; and one whose struct
  lacks the method is `missingMethod`, once its arguments are typed;
* operators have the types above, but a method that an operand's type
  lacks is `missingMethod`: found from the operands' types
  (`operandTy`, `binaryMisfit`, `unaryMisfit`) before they are
  read, once both are typed by `typeArg`, and else from their checked
  types. A binary operation is checked by `checkBinary`
  (`MojoGrimoire.Check.Binary`), given the checks of its operands that
  this mutual block makes. The operand of `not` and of
  $`\mathsf{truth}`, which `__bool__` borrows, is checked by reference,
  uncopied;
* $`[e^*]_t`, with $`t` a list or an array of $`u` and $`u` a type a
  variable may have, initializes $`t`: it passes each element as to a `var`
  parameter of type $`u`, and an array must have as many elements as its
  type says, or the literal is `noMatchingInit` $`t`; with $`t` the type
  $`?`, no type is expected, and the literal is an array of the type of
  its first element, whose other elements must have that type. Once
  every element is evaluated, the first element is read again from its
  place, or, for a subscript that Mojo reads late, from its getter's
  arguments, since the getter is called only then (`firstElemLocs`); so an element after it that moves that place is caught. When
  the literal's check fails in the type phase, its elements' own
  expressions are typed first, at any depth (`ownArgs`, `typedFirst`), so an element's own error comes before the literal's
  element type, as Mojo does; then its elements that are literals
  with no type expected are built in order (`literalElems`): an empty one
  has no type, and one with elements is checked in full, its copies
  included. The copy of any other element comes after the literal's
  misfit (`copyLast`). An empty literal that writes its list type,
  $`\mathsf{List}[u]()`, is `valueAsType` of a name $`u` hides, or
  `unknownVariable` of one that names no declaration, before anything
  else about it, so also before its convention rejects it as a temporary
  passed `mut` (`rejectTypeName`);
* $`[e]_{\mathsf{Int}}` has the type of $`e`, which must be an
  $`\mathsf{Int}`. Passed to a parameter, a literal whose type is
  not a list or an array is checked as a value, as is any literal
  passed to an initializer;
* $`[e^*]_{\mathsf{Int}}` of any other length, converted, is rejected by
  `rejectIntLiteral`, its elements typed and read as the
  section on the elements of literals says (`rejectIntElems`), a place
  typed by `typePlace`. Passed to a parameter, it is rejected by the
  call's fit;
* $`\mathsf{List}[u](e)` with one argument copies the elements of a list
  or an array. First, a $`u` in which a variable hides a name is
  `valueAsType` (`rejectHidden`), with any number of arguments. Its argument is passed by `ref`, as `len` takes its
  list: a place is located, its type must fit by `iterableFits`, and then
  it must be initialized; a call that returns a reference and is a
  located operand is passed as a location, and any other expression is
  checked as a value, whose type must fit. A string fits no initializer.
  A literal with no type expected is checked as the section on the
  elements of literals says (`checkIterableElems`), and typed by
  `iterableLiteralTy`: Mojo infers its type while it looks for an
  initializer, so a literal with no elements, or elements of different
  types, also inside a nested literal, fit none. A place passed so that
  may be changed, by the rule of `changedArgs` for a `ref` parameter, is
  recorded as changed. The expression is a $`\mathsf{List}[u]`;
* $`\mathsf{List}[u](\mathsf{range}(e^*))`, when the program declares no
  function or struct `range` and no variable in scope is named `range`, is
  the standard library's range, whose one to three arguments are
  checked in Mojo's order of passes, as `rangeList` says; a
  function of the program named `range` is typed as any other. First every
  argument is typed, as the section on the arguments of `range` says
  (`typeRangeArgs`), and an unknown name or a misfit of a call inside any
  argument is reported at once. An argument that holds a
  string or a call of `range` (`holdsStrOrRange`) is typed only in its
  other parts, by `typeArg`, in the type phase, and a call, also one with
  releases around it (`callForm`), is typed by reference, which leaves out
  only the copy of the value it returns a reference to: Mojo reports that copy after the misfit, and the
  copies inside the call before it. Then the call is `noMatchingInit` $`\mathsf{List}[u]`:
  when an argument is not an $`\mathsf{Int}`, holds a string or a
  `range`, or is an open literal other than one of $`\mathsf{Int}`s at
  any depth; when the first argument is an empty literal, or one whose
  first element, at any depth, is an empty literal; when there are not one
  to three arguments; or when $`u` is not $`\mathsf{Int}`. In the state
  before the typing, the arguments are then read as that section says
  (`readRangeArgs`). The first use of an uninitialized or invalidated value comes
  first, also among the places read late; then such a literal of
  $`\mathsf{Int}`s, or an empty one, or one of the wrong length nested in
  an argument, is `noMatchingInit`, as Mojo
  fails only when it instantiates the call; then a constant index out of
  range. Storage that the call of `range` uses for the last time ends once
  its arguments are read, as the destructions around that call say
  (`wrappedDrops`). `range` anywhere else is an unknown function, unless a variable
  hides it: a range is not a value of its own, and such a program is
  outside the subset;
* $`\mathsf{List}[u](e^+)` with more than one argument checks each
  argument on its own, locating a place without reading it, and is then
  rejected as `noMatchingInit` $`\mathsf{List}[u]`: no initializer of
  `List` takes its elements;
* a call of the standard library's `print`, when the program declares no
  function or struct `print` and no variable of that name hides it, types
  its arguments, then checks and marks them (`printArgs`), rechecks their
  places and literals, and has type $`\mathsf{None}`;
* the methods of a list take it `mut`, so they need a list the function
  may change; `len(e)`, when the program declares no function or struct
  `len` and no variable hides it, takes one list, array or $`\mathsf{Int}`
  and gives an $`\mathsf{Int}`: a place
  argument, or a call that returns a reference that is a located
  operand, is read, not copied. A $`\mathsf{Bool}`, `None` or a struct,
  or another number of arguments, fits no overload of `len`:
  `noMatchingInit`, found by `lenCall` before any argument is read. A literal argument has the type that inference gives it
  (`inferLenLiteral`), the array it initializes, so a misfit inside it
  is `noMatchingInit`, reported after its elements' own errors and before
  its copies (`copyLast`). It is checked by `lenLiteral` as a literal with
  no type expected is: its first element on its own, by this rule when it
  is such a literal (`lenFirst`), and the others converted to that
  element's type. One with no type, empty or whose first element
  is, at any depth (`emptyFirst`), is `noMatchingInit` once its elements
  are typed;
* $`\mathsf{drops}(e; p^*; q^*; r^*)`, which only the destruction of values adds, after
  checking, has the type of $`e`. Its hidden temporary cells are released
  as specified at `endTemps` and `checkBinaryTemps`. A `temp` expression
  initializes its named cell with the checked value (`checkTemp`).

In the instantiation phase, each call of a function, an initializer or a
method that the program declares is recorded once its arguments are
checked (`instCall`), for the order of the bodies that Mojo
instantiates.

The place operands of a call, a method call, a binary operator other
than `and` and `or`, a list literal and `print`, and the origins of an
operand among them that is a call that returns a reference and is a
located operand, are checked again once every operand is, by
`recheckLocs`; then the call records what it changes.
A place through the element of an $`\mathsf{Int}` passed `mut` or `ref`
is rejected by `rejectIntElemArg`, once its indices are checked.
Every index in a place is checked first, and must be an $`\mathsf{Int}`:
an index of a list or an array is an argument of `__getitem__`, which has
several overloads, so that a misfit is
`noMatchingMethod` (`checkIndex`), and one of an $`\mathsf{Int}` a
type mismatch. An index that is a place, a list literal or a string
literal is checked by `checkArg`, a list literal index of a list with its
misfit before its elements' copies (`copyLastIfList`); any other is
checked in full, its implicit copies included,
before its misfit, and only the copy of the value that a call returns a
reference to comes after it (`resultCopyLast`);
a constant index may not be negative, nor, into an array of $`n`
elements, $`n` or more, nor, into an $`\mathsf{Int}`, 1 or more. Mojo locates $`q` in $`q[i]` before it
evaluates $`i`, so $`i` may not invalidate $`q`, and then subscripts
$`q`, which changes an array that may change (`subscript`). Each $`q\,\hat{}` in a
place needs $`q` whole, as `p^` would, and a value that $`q\,\hat{}`
could transfer, by the conditions above.
Before that, $`p\,\hat{}` and each $`q\,\hat{}` in a place is rejected
when the value has no origin of its own, as $`\mathsf{transferFromElement}`,
once the place is typed as Mojo types it: from its
variable outward, each field, each indexed place before its index,
each index as an
$`\mathsf{Int}`, checked as an expression, whose own errors come first but for the later ones, and
each inner $`r\,\hat{}` as one that could transfer $`r`, initialized or
not, by the same rule and the `read` or `ref` parameter rule above,
unless $`r` is an $`\mathsf{Int}`, a $`\mathsf{Bool}` or a
$`\mathsf{None}`, which $`r\,\hat{}` leaves in place. So a moved list, an uninitialized
or invalidated index, or a constant index out of range is not reported
for an element's transfer.
A call or a method call that returns a reference gives the value it
points to, which must be implicitly copyable, unless the call is bound
with `ref`, passed by reference, or read by `len` or `print`.

The arguments of a call are checked in order against the parameters, each
by `checkArg`, after the exclusivity rule; a string literal fits no
overload, and a literal with no type that is or holds an empty literal
(`holdsEmpty`) fits no parameter but a list or an array: once its
elements are typed, the call's fit reports a type mismatch. A place is
passed by `passPlace`; a call that returns a
reference and is a located operand, passed to a `read`, `mut` or `ref`
parameter, as a location, which must be mutable for `mut`, or the call is
$`\mathsf{immutablePlace}`, named by its first origin; and any other
expression by its type, which must be the parameter's, a misfit coming
before the implicit copy of what a call returns a reference to, and
after every other error of the expression, its other copies included
(`resultCopyLast`). A `mut` parameter
needs a place or such a call; any other argument, $`q\,\hat{}` included,
is a temporary that cannot change, $`\mathsf{immutablePlace}`, as Mojo reports it, or a subscript read late $`\mathsf{notAList}`
(`notPlaceError`), with two exceptions: a $`q` with no origin of its own is
$`\mathsf{transferFromElement}`, as above, and any other $`q`, once it
has a type, whose variable is a `read` or `ref` parameter is
$`\mathsf{transferFromBorrowed}`, as Mojo reports them. A $`q\,\hat{}`
passed to a `var`, `deinit`, `read` or `ref` parameter is checked as a
transfer of $`q`, which the call takes once its arguments are read when
the parameter is `var` or `deinit`, and borrows otherwise.
The numbers of arguments and parameters must be equal. A literal of an
expected type passed to a function or a method is converted to the
parameter's type, and one that does not fit, or holds such a literal, is a
type mismatch, as Mojo reports it. A literal passed to a parameter is
read late, as a literal operand is, so what its elements read is checked
again with the other operands, once the call's arguments are
(`recheckArgs`), and a literal among the elements of a literal reads
only what the rule of `nestedLocs` gives;
so is a literal
$`[e]_{\mathsf{Int}}` passed `mut` or `ref`, a value read as the operand
$`e` would be.
Checking the arguments gives the mark of each.
A constant index that is negative or past the last element is a check
of the instantiation phase, which the other phases skip: into an array
or an `Int`, an error of the body, and into a list, an error that fails
as a call does (`InstEvent`). A comparison whose left literal holds an
inner literal of another length where an $`\mathsf{Int}` is expected
converts that literal, and its constraint fails when the call is
instantiated. A source-visible destruction is checked at its annotated use. Getter operands retain their receiver and their cleanup until the consuming operation loads them.

A call of `print` used as a value checks and marks its arguments: a string
literal is written as it is, and any other value is checked by reference at
a type `print` writes, and the call has the type $`\mathsf{None}`.
:::

```pins
MojoGrimoire.Check.checkExprAs 4383007653833555922

MojoGrimoire.Check.checkOperands 1473491280403230888

MojoGrimoire.Check.typeArg 10101783326696795933

MojoGrimoire.Check.typeArgs 15795244502492213005

MojoGrimoire.Check.ownArgs 4552322792875558073

MojoGrimoire.Check.literalElems 5549857628415585004

MojoGrimoire.Check.lenLiteral 6167676979632814730

MojoGrimoire.Check.lenFirst 411422023074761510

MojoGrimoire.Check.checkArgs 2860304374412060715

MojoGrimoire.Check.checkArg 13684318663159961768

MojoGrimoire.Check.checkIndices 16093215046157547062

MojoGrimoire.Check.indicesOf 16058994146487492807

MojoGrimoire.Check.checkIndex 7935136323866593357

MojoGrimoire.Check.requireOwnOrigin 10637229569018778476

MojoGrimoire.Check.typePlace 13251234755756810381
```
