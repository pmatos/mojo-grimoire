import VersoManual
import MojoGrimoire.Check.Invocation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkInvocation MojoGrimoire.Check.literalResult (pin := MojoGrimoire.Check.callOrder)
For a call with a signature, find the locations passed to its
parameters. Check each operand's own type before reporting an arity
error, then match the arguments in order. When the arguments have turns,
their own errors come first, as the text gives them, and the misfits
after, in the order of the parameters: those of the types, then the
implicit copies (`misfitsInTurn`). A String equality or
inequality with an operand of the wrong type has no matching method.
An ordering has a single candidate, so the same operand gives
`typeMismatch`. A quoted literal's operators `+`, `*` and the
comparisons are overloaded, so a misfit there has no matching method.
A named call of one of its methods, such as `"ab".__add__(1)`, and a
String's `*` have one candidate, so their misfit is `typeMismatch`. The copy of a quoted literal
is a literal of the same text, and the sum of two literals is the
literal of the joined text, however they nest
(`StringOp.literalResult`). After matching,
a mutable argument must be disjoint from all other borrowed places.
Conversion of a String to `Int` must be allowed to raise, even if its
argument is known to represent an integer, and so must a String's
`format`, whose template is known only when it runs. A literal's
`format` does not raise: its template is checked when its function is
instantiated, and an error there is `violatedConstraint`. The conditions of an operation on
vectors are checked then too (`vectorFault`). So
`"{}{}".format(1)` in a function that `main` reaches is rejected, and in
one that it never calls is not. Finally apply the changes
to the borrowed places and return the result type. The late getters
among the arguments wait for the call, which checks its steps
(`settleSteps`) and then makes their changes before its own.
:::

:::readable MojoGrimoire.Check.noneValue MojoGrimoire.Check.checkWriters MojoGrimoire.Check.writableArg MojoGrimoire.Check.checkWriting (pin := MojoGrimoire.Check.printable) (pin := MojoGrimoire.Check.finishPrint)
`String` and `print` both take a sequence of writable values. Each
argument is evaluated before the borrowed places are read together.
The late getters among them wait for the operation, which checks its
steps (`settleSteps`).
A value lacking the writing operation gives `notPrintable` in `print`
and `noMatchingInit` in `String`. The latter also has no initializer
for `None`. A variable named `None` is an ordinary argument instead. `String` gives a stored string and `print` gives `None`.
Writing a value instantiates its writer (`checkWriters`), so an error in
the instantiation of a struct's `write_to` rejects a program that prints
the struct, and a list whose elements cannot be copied is
`violatedConstraint`.
:::

:::readable MojoGrimoire.Check.stringIndexError MojoGrimoire.Check.checkSubscriptType MojoGrimoire.Check.rejectStringMethod (pin := MojoGrimoire.Check.sliceMisfit) (pin := MojoGrimoire.Check.operandTy.argumentTy)
String positions, and those of a variable of a literal type, require a
unit. A positional integer index in a read,
reference or assignment gives `ambiguousStringIndex`. This also applies
when a function value supplies the integer. A contiguous
positional slice gives `ambiguousStringSlice`, including on assignment.
This ambiguity comes before converting a nonempty literal of integers
into an optional bound. For example, `s[[0]:1]` gives the ambiguity,
while an empty literal or one containing a Boolean fits no getter.
An argument that fails to match a getter, such as a Boolean index or a
strided slice, gives `noMatchingMethod`. An error in the expression for
the index comes first. The call `s.__len__()` gives
`ambiguousStringLength`, like `len(s)`. On a quoted literal, a name that
the literal does not declare is `unknownAttribute`. A `join` with no
argument or more than one is `arityMismatch`, and one whose argument is
not a list or an array of values that can be written and copied, such
as a String, an empty list literal or a list literal of list literals,
is `typeMismatch`. A `format` argument that cannot be written, such as
`None`, is `notPrintable`.
:::

:::readable MojoGrimoire.Check.tupleIndexError
*Rule: an index into a tuple.* The index of a tuple is an `Int` whose value
is known before the program runs. A floating-point index is
`violatedConstraint`, and one of any other type is `typeMismatch`. An `Int` that is not known, since it reads a variable, a
parameter, a field or an element, is `valueAsType`, whether the element is
read or assigned.
:::

:::readable MojoGrimoire.Check.checkLayout MojoGrimoire.Check.finishText
*Rule: the types of `sep` and `end`.* `print` takes a String or a string literal
for each, and `String` a string literal alone, so no form of `String` matches a
String there. `sep` is checked before `end`, and both after the values.
:::

```pins
MojoGrimoire.Check.checkInvocation 10493565166584101520

MojoGrimoire.Check.callOrder 4692337122464703614

MojoGrimoire.Check.writableArg 1434994593095433792

MojoGrimoire.Check.checkWriting 10837808588829634124

MojoGrimoire.Check.printable 394578785866903474

MojoGrimoire.Check.finishPrint 6341958214304622851

MojoGrimoire.Check.checkSubscriptType 8115491487557981731

MojoGrimoire.Check.sliceMisfit 5323569698274084071

MojoGrimoire.Check.stringIndexError 6871042375633108097

MojoGrimoire.Check.rejectStringMethod 9541521519865200219


MojoGrimoire.Check.operandTy.argumentTy 6633935684301687213

MojoGrimoire.Check.noneValue 10949329620035143914

MojoGrimoire.Check.literalResult 9785807011537525851

MojoGrimoire.Check.checkWriters 277892264906505188

MojoGrimoire.Check.tupleIndexError 6619270326617843082

MojoGrimoire.Check.checkLayout 1419058114081047902

MojoGrimoire.Check.finishText 2622910652301819878
```
