import VersoManual
import MojoGrimoire.Check.Expr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions and arguments: readable blocks" =>

:::moduleDocs
:::

Expressions and call arguments are checked in evaluation order.
A transfer `p^` leaves `p` uninitialized (`MojoGrimoire.Check.Transfer`). Before a field or a method, `p^`
borrows `p`, which must be whole and could be transferred, and cannot be
changed through it; a method whose `self` is `var` or `deinit` takes it,
once the arguments are read. A place passed as an argument is passed by its
parameter's convention (`passPlace`), and so is a call that returns a
reference and is a located operand (`MojoGrimoire.Check.locOf`), passed to
a `read`, `mut` or `ref` parameter or to `len`: it is not copied, and it
stands for its origins. The operands read late, and the places that a call
changes, are checked as `MojoGrimoire.Check.Change` says. An argument that
does not fit is reported as `MojoGrimoire.Check.Fit` says, which also gives
the rules of literals and of `List[u](…)`. The
elements of some literals are checked as `MojoGrimoire.Check.Elems` says,
and the arguments of `range` as `MojoGrimoire.Check.Range` says.
Temporary expressions added by the destruction of values fill and
release hidden variables.

:::readable MojoGrimoire.Check.checkExprAs MojoGrimoire.Check.printArg MojoGrimoire.Check.printArgs MojoGrimoire.Check.typeArg MojoGrimoire.Check.typeArgs MojoGrimoire.Check.ownArgs MojoGrimoire.Check.literalElems MojoGrimoire.Check.lenLiteral MojoGrimoire.Check.lenFirst MojoGrimoire.Check.checkArgs MojoGrimoire.Check.checkArg MojoGrimoire.Check.checkIndices MojoGrimoire.Check.indicesOf MojoGrimoire.Check.checkIndex MojoGrimoire.Check.requireOwnOrigin MojoGrimoire.Check.typePlace (pin := MojoGrimoire.Check.checkConstantIndex) (pin := MojoGrimoire.Check.passIntElem) (pin := MojoGrimoire.Check.subscript) (pin := MojoGrimoire.Check.listIndexOrder) (pin := MojoGrimoire.Check.rejectHiddenIndex) (pin := MojoGrimoire.Check.checkDeref) (pin := MojoGrimoire.Check.lenMisfit) (pin := MojoGrimoire.Check.lenCall)
*Rule: expressions.* An expression is checked from left to right, and has a
type:

* a literal has its type, a constant of a number type that type, a quoted literal the literal type of its text,
  and an untyped list literal of quoted literals is a list of `String`;
* a call of a raising declaration requires permission to raise after
  its arguments have matched. A raising function and the protected
  body of a handler grant that permission. The bare `raise` also
  needs a current error;
* the indices of a place are checked (`indicesOf`) as Mojo types
  the place, starting at its variable or the call returning its
  location. Each place that a subscript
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
  `rejectNoneCopy` reports after typing the indices. A list or an array whose
  element type cannot be copied is `violatedConstraint`, at any depth of
  lists and arrays, and a struct that cannot be copied has no `.copy()`,
  `notCopyable`;
* $`f(e^*)` and $`p.m(e^*)` pass their arguments to the parameters of
  their signature, $`p` first, by the convention of the method's `self`,
  and have its result type; when $`f` names a struct, the call is an
  initializer, whose misfits are `noMatchingInit`; a method call is
  checked by `methodCall`, then `afterMethod`, and the misfits of `pop`, which has several
  overloads, are `noMatchingMethod`; a receiver $`q\,\hat{}` of a method
  whose `self` is `var` or `deinit` is not copied: once the arguments are
  checked and read again, $`q` is transferred. When a variable in scope has the name
  $`f` and its type has no `__call__`, the call is rejected by
  `rejectCalledVar`, once its arguments are typed by `typeArgs`.
  A method call $`p.m(e^*)` resolves its arguments (`resolveMethodArgs`)
  and takes its signature from `calledMethodSig`:
  when the receiver's type has no method $`m` but a field $`m`, it is a
  call of that field, rejected once its arguments are typed.
  A call of an overloaded name that no declaration fits is
  `noMatchingInit`, or `noMatchingMethod` for $`p.m(e^*)`, and one that
  two declarations fit equally well is `ambiguousCall`, once its
  arguments are typed, so that an argument's own error comes first.
  A call checks its signature (`resolveCallee`, `lateResolution`).
  An undeclared callee is `unknownVariable`.
  A library call of `range` gives the range type determined by its
  arguments (`checkRange`). The functions `iter` and `next` on a range
  follow the rules of `checkIteration`. A `for` loop copies the range.
  Testing and advancing
  both read the cursor. The test gives `Bool`, and advancing gives
  the element type (`checkCursor`).
  The errors of a call come in Mojo's order (`callOrder`): each
  argument's own expression first, typed by `ownArgs`, a literal by its
  elements. A subscript on a variable named `List` or `Array` keeps
  its index error here (`rejectHiddenIndex`). Next come the number of
  arguments, each argument's type and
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
  (`operandTy`, `binaryMisfit`, `unaryOperandMisfit`) before they are
  read, once both are typed by `typeArg`, and else from their checked
  types. When that method is lacking for a unary operator on a literal,
  the subscripts read late among its elements are read first, the copies
  of their indices included. A binary operation is checked by `checkBinary`
  (`MojoGrimoire.Check.Binary`), given the checks of its operands that
  this mutual block makes. The operand of `not` and of
  $`\mathsf{truth}`, which `__bool__` borrows, is checked by reference,
  uncopied;
* $`[e^*]_t`, with $`t` a list or an array of $`u` and $`u` a type a
  variable may have, initializes $`t`: it passes each element as to a `var`
  parameter of type $`u`, and an array must have as many elements as its
  type says, or the literal is `noMatchingInit` $`t`; with $`t` the type
  $`?`, no type is expected, and the literal is an array of the type of
  its first element. The rest must have that type. Once every element
  is evaluated, the first element's place, returned reference origins
  or late getter arguments must still be valid (`lateLocs`). One that is
  no operand is then built from its elements in their order
  (`bareLiteral`). A retained
  literal releases the getter's places at load. When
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
* $`\mathsf{List}[u](e)` with one argument, and
  $`p.\mathsf{\_\_init\_\_}(e)` on a list $`p` of $`u`, make a new list
  as the section on the argument of a new list says (`checkListSource`).
  In the first, a $`u` in which a variable hides a name is `valueAsType`
  (`rejectHidden`), with any number of arguments. In the second, the
  indices and the type of $`p` come first. With any other number of
  arguments than one, each is typed (`ownArgs`), and then a call with any
  argument is `noMatchingMethod`;
* $`\mathsf{List}[u](e^+)` with more than one argument types each
  argument on its own (`ownArgs`), without reading a place or a subscript
  read late, and is then rejected as `noMatchingInit` $`\mathsf{List}[u]`:
  no initializer of `List` takes its elements;
* a call of the prelude `String` constructor borrows the same writable
  arguments as `print` and gives a stored String. A bare `None` is a
  known but unwritable argument here. An undeclared variable in any
  argument is diagnosed before this mismatch. A String operation
  checks the receiver first, then its operands in order. A positional
  index or contiguous slice requires a unit, including on assignment.
* a call of the standard library's `print`, when the program declares no
  function or struct `print` and no variable of that name hides it, types
  its arguments, checks and marks them (`printArg`, `printArgs`),
  rechecks their places and literals, then moves the elements of
  converted literals (`checkPrintMoves`). The call has type $`\mathsf{None}`;
* the methods of a list take it `mut`, so they need a list the function
  may change; `len(e)`, when the program declares no function or struct
  `len` and no variable hides it, takes one list, array, range or number
  and gives an $`\mathsf{Int}`: a place
  argument, or a call that returns a reference that is a located
  operand, is borrowed for reading. A $`\mathsf{Bool}`, `None`, a user-defined
  struct or another number of arguments fits no overload of `len`.
  This gives `noMatchingInit` at `lenCall` before any argument is read.
  The late getters in its argument wait for it, as in a call
  (`settleSteps`): `len([m[xs], xs[0]])` is rejected when the getter of
  `m` takes `xs` `mut`.
  A length request on a String gives `ambiguousStringLength`.
  A literal argument has the type that inference gives it
  (`inferLenLiteral`), the array it initializes, so a misfit inside it
  is `noMatchingInit`, reported after its elements' own errors and before
  its copies (`tierLast`). As for a bare literal, `lenLiteral` takes the
  first element's type recursively (`lenFirst`), a `String` for a quoted
literal, converts the others
  to that type and checks late reads before releasing getter operands. An empty literal or an empty first
  element at any depth (`emptyFirst`) gives `noMatchingInit` once its
  elements are typed;
* a function used as a value, and a call of a value, are checked as
  the sections "The order of a call's errors" and "Calls of values" say
  (`funRefAt`, `checkValueCall`);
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
A lane of an $`\mathsf{Int}` passed `mut` or `ref` supplies a temporary.
A `mut` temporary must permit writing back to the original place.
Every index in a place is checked first, and must be an $`\mathsf{Int}`:
an index of a list or an array is an argument of `__getitem__`, which has
several overloads, so that a misfit is
`noMatchingMethod` (`checkIndex`). For an $`\mathsf{Int}` or a
range a wrong index type gives `typeMismatch`, but a floating-point index
of a range `violatedConstraint` (`callFit`). For a list, array or
range, a place, a list literal or a quoted literal is checked by
`checkArg`. A list literal used to index a list or range has its misfit reported
before its elements' copies (`listIndexOrder`). Any other argument is
checked in full before its misfit, including implicit copies. Only
the copy of a value that a call returns a reference to comes after it
(`resultCopyLast`).
Mojo locates $`q` in $`q[i]` before evaluating $`i`, so $`i` may not
invalidate $`q` (`subscript`). It then checks a constant index against
the receiver's bounds (`checkConstantIndex`). A range has no such bounds.
Each $`q\,\hat{}` in a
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
for an element's transfer. A subscript of a struct is a call of its
getter, whose value has no origin of its own either.
A call or a method call that returns a reference gives the value it
points to, which must be implicitly copyable, unless the call is bound
with `ref`, passed by reference, or read by `len` or `print`.

The arguments of a call are checked in order against the parameters, each
by `checkArg`, after the exclusivity rule; a quoted literal fits an
overload only where it converts to the parameter's type, and a literal with no type that is or holds an empty literal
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
is a temporary that cannot change, $`\mathsf{immutablePlace}`, as Mojo
reports it (`notPlaceError`), but a subscript read late, whose getter's
result is a temporary that its setter stores back (`lateMutArg`), with
two further exceptions: a $`q` with no origin of its own is
$`\mathsf{transferFromElement}`, as above, and any other $`q`, once it
has a type, whose variable is a `read` or `ref` parameter is
$`\mathsf{transferFromBorrowed}`, as Mojo reports them. A $`q\,\hat{}`
passed to a `var`, `deinit`, `read` or `ref` parameter is checked as a
transfer of $`q`, which the call takes once its arguments are read when
the parameter is `var` or `deinit`, and borrows otherwise.
The argument and parameter counts must agree. A literal converts to its
parameter's type. A misfit, even inside a nested literal, is a type
mismatch except in `extend`, where it is `noMatchingMethod`. A literal passed to a parameter is
read late, as a literal operand is, so what its elements read is checked
again with the other operands, once the call's arguments are
(`recheckArgs`), and a literal among the elements of a literal reads
only what the rule of `nestedLocs` gives;
so is a literal
$`[e]_{\mathsf{Int}}` passed `mut` or `ref`, a value read as the operand
$`e` would be.
Checking the arguments gives the mark of each.
Constant bounds are checked at instantiation. An index outside
the bounds of an array or an `Int` gives an error of the body.
A negative list index fails as a call does (`InstEvent`).
A comparison whose left literal holds an
inner literal of another length where an $`\mathsf{Int}` is expected
converts that literal, and its constraint fails when the call is
instantiated. A source-visible destruction is checked at its annotated use. Getter operands retain their receiver and their cleanup until the consuming operation loads them.

In either form of `print`, an unresolved literal gives `typeMismatch`
after the arguments' own expressions are typed. Literal text prints
directly. Other values are read by reference at a printable type.
:::

```pins
MojoGrimoire.Check.lenMisfit 9635601119644291279

MojoGrimoire.Check.lenCall 11642759631787255279

MojoGrimoire.Check.printArg 15717708290536063683

MojoGrimoire.Check.printArgs 14091589680888122151

MojoGrimoire.Check.checkExprAs 7212502999455104309

MojoGrimoire.Check.typeArg 440303685365625897

MojoGrimoire.Check.typeArgs 4008285502710225545

MojoGrimoire.Check.ownArgs 7771487286558012408

MojoGrimoire.Check.literalElems 11539485927993404308

MojoGrimoire.Check.lenLiteral 9344605944212560060

MojoGrimoire.Check.lenFirst 3184043151273120837

MojoGrimoire.Check.checkArgs 17823675694454849313

MojoGrimoire.Check.checkArg 11386386555466469434

MojoGrimoire.Check.checkIndices 16093215046157547062

MojoGrimoire.Check.indicesOf 16055509282884754082

MojoGrimoire.Check.checkIndex 13784261418091577928

MojoGrimoire.Check.requireOwnOrigin 2103366807724619719

MojoGrimoire.Check.typePlace 16579293624792521951

MojoGrimoire.Check.checkConstantIndex 14322305353298654788

MojoGrimoire.Check.passIntElem 14818249571147026229

MojoGrimoire.Check.subscript 2603744989080683653

MojoGrimoire.Check.listIndexOrder 9321236622033717286

MojoGrimoire.Check.rejectHiddenIndex 11366079808930132937

MojoGrimoire.Check.checkDeref 4919198083234723999
```
