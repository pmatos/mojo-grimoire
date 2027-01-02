import VersoManual
import MojoGrimoire.Check.Invocation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkInvocation MojoGrimoire.Check.literalResult MojoGrimoire.Check.checkOptions (pin := MojoGrimoire.Check.callOrder)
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
a mutable argument must be disjoint from all other borrowed places. A
conditional that is a reference to one of two places borrows only the one
that it chooses, so its two places may overlap.
Conversion of a text to a number must be allowed to raise, even if its
argument is known to represent one, and so must `ord` of a String and its
`format`, whose template is known only when it runs. A literal's
`format` does not raise: its template is checked when its function is
instantiated, and an error there is `violatedConstraint`. So is the use of a
field that lacks a trait in what the library makes of a struct, and `repr` of a list whose elements cannot be copied. The conditions of an operation on
vectors are checked then too (`vectorFault`), and so are the values in brackets of
some functions (`checkOptions`). A `load` that releases, a `store` that acquires, and a
`prefetch` for writing through a pointer that only reads are `violatedConstraint`. So
`"{}{}".format(1)` in a function that `main` reaches is rejected, and in
one that it never calls is not. Finally apply the changes
to the borrowed places and return the result type. The late getters
among the arguments wait for the call, which checks its steps
(`settleSteps`) and then makes their changes before its own.
The origins in the type of any other result are those of the arguments
(`settledSig`).
:::

:::readable MojoGrimoire.Check.textFit MojoGrimoire.Check.checkTextPosition
*Rule: positions known before the program runs.* A negative literal as a position in a text,
as in `s[byte=-1]`, is an error found when the function is instantiated. A bound of
a slice that fits no form of the getter leaves the call with no matching method.
:::

:::readable MojoGrimoire.Check.noneValue MojoGrimoire.Check.checkWriters MojoGrimoire.Check.checkTextWriters MojoGrimoire.Check.writableArg MojoGrimoire.Check.checkWriting (pin := MojoGrimoire.Check.printable) (pin := MojoGrimoire.Check.finishPrint)
`String` and `print` both take a sequence of writable values. Each
argument is evaluated before the borrowed places are read together. An error in an argument's own
expression comes at once, and a value that cannot be written after those.
The late getters among them wait for the operation, which checks its
steps (`settleSteps`).
A value lacking the writing operation gives `notPrintable` in `print`
and `noMatchingInit` in `String`. The latter also has no initializer
for `None`. A variable named `None` is an ordinary argument instead. `String` gives a stored string and `print` gives `None`.
Writing a value instantiates its writer (`checkWriters`), so an error in
the instantiation of a struct's `write_to` rejects a program that prints
the struct, and a list whose elements cannot be copied is
`violatedConstraint`. `format` instantiates both what `print` writes of each
argument and its representation, whichever the template asks for, and `join` the
first of the two for its elements (`checkTextWriters`). `print` calls six C functions (`recordPrint`).
A `String` made of anything but a literal is a write of a text.
:::

:::readable MojoGrimoire.Check.recordWrite (pin := MojoGrimoire.Check.writtenStructs)
*Rule: a write to a file descriptor.* A descriptor calls the C function `write` for each text that it is
given (`sendingCall`), an empty one too, and `write` then has one signature in the program. Each value is a
text here, but for a struct that writes itself: its `write_to` says whether it writes a text. So `out.write()` calls nothing,
nor does `out.write(s)` when the `write_to` of `s` writes nothing. What a t-string writes is always a text.
:::

:::readable MojoGrimoire.Check.checkWriter (pin := MojoGrimoire.Check.requireMutableArg) (pin := MojoGrimoire.Check.checkExclusive)
*Rule: writing to a writer.* A write takes its writer `mut`, so the writer is a
place that has a value, else `uninitializedUse`, and may change, else `immutablePlace`, and no value that is written may be
a part of it, else `argumentExclusivity`: `s.write(s)` and `b.write(b.n)` are
rejected. In `b.n.write_to(b)` the value is the receiver, and a number is
passed by value there. An argument that cannot be written is `notPrintable`.
`write` of a `String` has two overloads, so there each of `immutablePlace` and
`notPrintable` is `noMatchingMethod`. What a write calls is noted when its function is instantiated (`recordWrite`).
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
`ambiguousStringLength`, like `len(s)`. A name that a `String` or a quoted literal
does not declare is `unknownAttribute`, whatever its arguments are. A `join` with no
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
*Rule: the types of `sep` and `end`.* `print` takes a String, a `StaticString` or a part of a text
for each, and `String` a string literal or a `StaticString`, so no form of `String` matches a
String there. `sep` is checked before `end`, and both after the values, which may not
be views and places that change one another (`checkViewAccess`).
:::

:::readable MojoGrimoire.Check.shownPointer MojoGrimoire.Check.checkPointerAccess
*Rule: pointers among printed values.* Two arguments of `print` or `String` that
reach one place are `argumentExclusivity` when one of them is a pointer that can
change it. So neither `print(p, p)` nor `print(p, a)` is valid for a pointer `p`
that can change its target `a`. Only the text of the pointer is written, but the pointer itself is
the argument.
:::

```pins
MojoGrimoire.Check.checkWriter 9178543098527428069

MojoGrimoire.Check.requireMutableArg 5768506084584153655

MojoGrimoire.Check.checkExclusive 4999431548155915247

MojoGrimoire.Check.checkInvocation 12977477660963593068

MojoGrimoire.Check.callOrder 8785426352198096248

MojoGrimoire.Check.writableArg 7062821031829819112

MojoGrimoire.Check.checkWriting 7043797770987505115

MojoGrimoire.Check.printable 11959962396629291049

MojoGrimoire.Check.finishPrint 11554550925035764735

MojoGrimoire.Check.checkSubscriptType 3379370073859829010

MojoGrimoire.Check.sliceMisfit 892760068177364060

MojoGrimoire.Check.stringIndexError 11125678028002649899

MojoGrimoire.Check.rejectStringMethod 6302300620714644021

MojoGrimoire.Check.operandTy.argumentTy 6468481563433194214

MojoGrimoire.Check.noneValue 16719045069707091507

MojoGrimoire.Check.literalResult 10109241074776304363

MojoGrimoire.Check.checkWriters 1423773812322231888

MojoGrimoire.Check.tupleIndexError 12100855453900809343

MojoGrimoire.Check.checkLayout 8036847945987260363

MojoGrimoire.Check.finishText 8957734610484268520

MojoGrimoire.Check.checkPointerAccess 7378585474169458465

MojoGrimoire.Check.textFit 3526733562312815706

MojoGrimoire.Check.checkTextPosition 16105608507232970966

MojoGrimoire.Check.checkTextWriters 12394272537624227114

MojoGrimoire.Check.shownPointer 2570531892872860057

MojoGrimoire.Check.checkOptions 1046952648568181433

MojoGrimoire.Check.recordWrite 15384501024412093961

MojoGrimoire.Check.writtenStructs 14487148817243995742
```
