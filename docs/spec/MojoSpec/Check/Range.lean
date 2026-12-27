import VersoManual
import MojoGrimoire.Check.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Range`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The arguments of range: readable blocks" =>

:::moduleDocs
:::

A list construction and a `for` loop take the same one, two or three
arguments of `range`. Their types are resolved before any are read.

:::readable MojoGrimoire.Check.typeLiteral MojoGrimoire.Check.typeRangeArgs
*Typing the arguments of `range`.* Each argument has the type of the
first, which is the type of the range's elements. A literal of a number
has taken that type by then, or is an `Int` or a `Float64` when it comes
first. An open literal also fits when every element that is not
itself a literal has that type, at every depth. In the first argument
neither the literal itself nor the first element at any depth may be
empty. The length of a literal that fits is checked at instantiation.
:::

:::readable MojoGrimoire.Check.readRangeArgs
*Rule: reading the arguments of `range`.* The arguments are then read in
order as arguments passed to `read` parameters, and an open
literal's elements in turn: a place once the `checkIndices` it is given
has checked its indices, read late with what the index of an element of
an `Int` reads, and any other argument by the check it is given.
An error of the instantiation phase is recorded (`lateErrors`), and the
arguments and elements after it are still read, so that `checkRange`
reports the passes in Mojo's order. A literal of the wrong length
is recorded even when its elements are Boolean.
:::

:::readable MojoGrimoire.Check.boolForm MojoGrimoire.Check.boolRange
*Boolean arguments.* If the first argument is a `Bool` or an open
literal of Booleans, the other arguments may take the same form or
consist of integer literals, including an empty literal. Then the
arguments resolve to a range of Booleans. A typed list, even when
empty, does not fit an open literal.
:::

:::readable MojoGrimoire.Check.resolveMethodArgs MojoGrimoire.Check.resolveMethodArgs.holdsRange MojoGrimoire.Check.resolveMethodArgs.containsRange (pin := MojoGrimoire.Check.rejectAfter)
*Method arguments.* A call resolves to the same signature in a
value or reference context (`calledMethodSig`). A range subscript
expects a single index. A slice gives `typeMismatch` there, even
on the left of an assignment. Its bounds are typed first.

A range, including one inside an array literal, fits no initializer
of a number or a `Bool`
called by name. The elements are examined individually even when
the literal has no common type or has releases attached.
A typing error in any argument comes before the misfit, which gives
`noMatchingMethod` before instantiation.
:::

:::readable MojoGrimoire.Check.checkIteration (pin := MojoGrimoire.Check.iterationResult) (pin := MojoGrimoire.Check.checkRaises) (pin := MojoGrimoire.Check.iterationMisfit) (pin := MojoGrimoire.Check.operandTy.argumentTy) (pin := MojoGrimoire.Check.operandTy.formTy) (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder) (pin := MojoGrimoire.Check.passIntElem) (pin := MojoGrimoire.Check.passPlace) (pin := MojoGrimoire.Check.requireMutableArg)
*Explicit iteration.* For a range `r`, `iter(r)` returns a copy and
`next(r)` gives an element. Both calls type their arguments before
testing the number supplied. Each takes one. With another number,
`iter` gives `noMatchingInit` and `next` gives `arityMismatch`.
An integer, a vector, a Boolean or `None` fits no overload of `iter`, and the name of an
overloaded function is `ambiguousCall`.
Passing the result of a call through a function value follows
the same rules as passing the result of a direct call.

The argument of `next` must be a mutable place. Passing a temporary
such as `iter(r)`, `r[0]` or `print(1)` gives `immutablePlace`. A mutable
integer, vector, Boolean, list, array, `String` or value of type `None` gives `typeMismatch`. A lane
of an integer must fit the parameter before it can be written back.
Thus `next(r[0][0])` gives `typeMismatch` even though the integer
computed by `r[0]` cannot change. A struct of the program must be such a place
too. Once the argument matches, `next`
requires permission to raise, even if the result is discarded.
:::

:::readable MojoGrimoire.Check.RangeUse MojoGrimoire.Check.checkRange MojoGrimoire.Check.checkCursor (pin := MojoGrimoire.Check.settleOperands) (pin := MojoGrimoire.Core.RangeType.supported) (pin := MojoGrimoire.Check.operandTy.rangeElem)
*Using a range.* A missing or fourth argument or a set of arguments
that fits neither form gives `noMatchingInit`, after every argument
has been typed. For instance, `range(Int8(1), Int16(4))` and
`range(1, Int8(4))` fit no form, and `range(Int8(1), 4)` is a range of
`Int8`. A list requires a range of its own element type. Its own misfit, after the errors of the
arguments, copies among them, gives `noMatchingInit` for `List[T](…)`, or
`noMatchingMethod` for an explicit `xs.__init__(…)`.

Reading starts from the state before typing. Each earlier location
read late is checked again after the last argument. A getter read
late can also change a list whose element a later operand reads.
In that case the reference to the element is invalid. Uninitialized or
invalidated uses come before instantiation errors. A constant index
outside an array or an integer comes before a literal of the wrong
length, which gives `noMatchingInit`. Where their order depends on
optimization, the order with the index first is used. A range of elements
that its form does not support (`RangeType.supported`) fails a
constraint at instantiation, giving `violatedConstraint`. So does
`range(2.0)`, which has no step. For example, `range(True)` reaches that constraint in a loop but
`List[Int](range(True))` fails to match a list initializer first.
A negative constant index of a list fails as a call.

A cursor test reads the snapshot. Advancing also requires the cursor
to be mutable and gives the range's element type. A Boolean range binds
a Boolean when typing the body. For example, `var n: Int = i` in
`for i in range(True):` gives `typeMismatch` even in an uncalled
function, where the constraint has yet to apply.
:::

```pins
MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864

MojoGrimoire.Check.operandTy.formTy 18196407808375019405

MojoGrimoire.Check.operandTy.argumentTy 6468481563433194214

MojoGrimoire.Check.iterationMisfit 7234894197977700603

MojoGrimoire.Check.checkRaises 13548150950006310715

MojoGrimoire.Check.iterationResult 12211267176712237581

MojoGrimoire.Check.checkIteration 17562961071132990193

MojoGrimoire.Check.passIntElem 11343079909468088520

MojoGrimoire.Check.passPlace 16574815206412652420

MojoGrimoire.Check.rejectAfter 6631156798241556546

MojoGrimoire.Check.resolveMethodArgs.containsRange 15458242166336362480

MojoGrimoire.Check.resolveMethodArgs.holdsRange 9352929079987599607

MojoGrimoire.Check.resolveMethodArgs 2868894479248901823

MojoGrimoire.Check.boolForm 11572528249857382779

MojoGrimoire.Check.typeLiteral 17235158180168158788

MojoGrimoire.Check.typeRangeArgs 5753235870324018526

MojoGrimoire.Check.readRangeArgs 3321200061072606637

MojoGrimoire.Check.boolRange 13041879686768633192

MojoGrimoire.Check.RangeUse 1230848395850683046

MojoGrimoire.Check.checkRange 3651805458039784012

MojoGrimoire.Check.checkCursor 3909706673569149902

MojoGrimoire.Check.requireMutableArg 5768506084584153655

MojoGrimoire.Check.settleOperands 6514795425526002059

MojoGrimoire.Core.RangeType.supported 14515910963556066542

MojoGrimoire.Check.operandTy.rangeElem 7685493223549626257
```
