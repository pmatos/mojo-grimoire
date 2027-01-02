import VersoManual
import MojoGrimoire.Check.LiteralFit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.LiteralFit`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Literals and list sources that fit: readable blocks" =>

:::moduleDocs
:::

How literals, and the sources of `List[u](…)`, fit what is expected.

With one argument, `List[u](e)` copies the elements of a list or an array
of `u`, which can be copied: `e` is passed by `ref`, as `len` takes
its list, and a mutable place passed so may be changed. `List[u](range(…))`,
when neither the program nor a variable in scope is named `range`, takes
one to three numbers of one integer type, read as `read` arguments, and
needs `u` to be that type; a misfit is `noMatchingInit`, but a range of
floating-point numbers is `violatedConstraint`. Its errors come in Mojo's
order of passes: typing errors in any argument first, then the misfits of
`range`, then uses of uninitialized or invalidated values, then a
constant index out of an array's or an `Int`'s range, a literal
of `Int`s of the wrong length, and a negative constant index of a `List`,
which fails as a call. Between
a literal and a constant index into an array Mojo's order depends
on the optimization level and is left undefined, and the constant index
is reported first, `-O3`'s order. A range is a value in its own right.
A stored range of an integer type `T` fits `List[T]` too. A quoted literal fits
where a `String` is expected, and fits no other type.

:::readable MojoGrimoire.Check.iterableFits
*Rule: a source of $`\mathsf{List}[u](e)`.* The one argument of
$`\mathsf{List}[u](e)` fits the initializer of `List` from any iterable
when its type is a list, a borrowed list iterator or an array of $`u`, and $`u` can be copied,
explicitly or implicitly. A range whose elements have the type $`u` also fits when that is an
integer type. When it is a floating-point type, the range is chosen but
fails a constraint, `violatedConstraint`, at instantiation.
Any other type fits no initializer, and is the
error given for that: `noMatchingInit` $`\mathsf{List}[u]` in the
construction, and `noMatchingMethod` in an explicit initialization
(`checkListSource`).
:::

:::readable MojoGrimoire.Check.literalElem
*Definition: a literal of an expected type.* A literal of $`n` elements
whose type $`t` is expected where it stands must have a list or an array
type of an element type $`u` a variable may have (`declarableTy`),
otherwise `valueAsType` when a variable hides a name in $`t`, or
`unknownVariable` when it names a struct the program does not declare, and
an array type must have the size $`n`. A size that differs does not fit: an initialization of $`t` reports
it as `noMatchingInit` $`t`, and a conversion for a function's parameter
as a type mismatch.
:::

:::readable MojoGrimoire.Check.emptyFirst
*Definition: a literal with no type.* A literal with no type expected is
empty, or its first element is such a literal, at any depth. Passed to
`len`, it has no type, and fits no overload.
:::

:::readable MojoGrimoire.Check.holdsEmpty
*Definition: a literal that holds an empty one.* A literal is empty, or
one of its elements is a literal that holds an empty one, at any depth.
With no type expected, it has no type of its own.
:::

:::readable MojoGrimoire.Check.iterableLiteralTy
*Definition: the type of a literal argument of $`\mathsf{List}[u](e)`.*
Given the type of each element of a literal with no type expected, the
literal is an array of the type of its first element, a `String` for a
quoted literal, which must be a type a variable may have. Mojo infers that type while it looks
for an initializer, so a literal with no elements, or an element of
another type, fits no initializer, and is the error given for that. The
places that the elements are read from
are checked again once every element is evaluated. This includes
places in nested literals, which are read before any direct transfer
among the elements. In `[[a[0]], a^]`, the first element reads `a[0]`
before the second moves `a`. In `[[a[0]], take(a^)]`, the call has
already taken `a` by then.

For example, if `g()` returns nothing, `[g()]` has type `Array[None, 1]`.
The element type `None` differs from `Int`, so `List[Int]([g()])`
gives `noMatchingInit`.
:::

:::readable MojoGrimoire.Check.callForm
*Definition: a call form.* An expression is a call form when it is a
call or a method call, also one with releases around it.
:::

:::readable MojoGrimoire.Check.RangeArgs MojoGrimoire.Check.RangeArgs.append
*Definition: what reading the arguments of a range finds.* Reading the
arguments of `range`, once they are typed, records the errors of the
instantiation phase in the order they are reported: the first constant
index out of range, then whether a
nested literal of $`\mathsf{Int}`s of the wrong length fails when the call
is instantiated. It also
pairs each operand read without an error with the places it reads late
and its mark. Literal elements retain their order. Two records join,
the first's errors first.
:::

:::readable MojoGrimoire.Check.checkConstantIndex (pin := MojoGrimoire.Check.fixedLength)
*Constant indices.* At instantiation an array index must be at least
zero and less than the array length. The only lane of an `Int` has
index zero. A negative list index fails when the getter is instantiated.
An index into a range has neither an upper nor a lower bound.

An index is constant when it is a number that is written: literals and
numbers such as `Int(3)`, with operators. `//`, `%` and `**` on two numbers of a type, such as
`Int(9) % 5`, are computed as the program runs, where a wrong index is a run-time error.
:::

:::readable MojoGrimoire.Check.wrongIntLiteral MojoGrimoire.Check.typedAhead MojoGrimoire.Check.rejectIntLiteral
*Rule: a literal of the wrong length where an $`\mathsf{Int}` is
expected.* A literal $`[e^*]_{\mathsf{Int}}` of any length but 1, which
`wrongIntLiteral` picks out, fits no initializer of $`\mathsf{Int}`,
which is $`\mathsf{SIMD}[\mathsf{int}, 1]`. Mojo
types its elements before it reads any. So each element is typed first,
in the type phase, which finds no error of a later phase. The first element that is no $`\mathsf{Int}`, nor such
a literal of $`\mathsf{Int}`s, is a misfit, reported before any element
is read: by a function or a method, which converts the literal, as a type
mismatch, and by an initializer of $`t` as `noMatchingInit` $`t`. With no
misfit, the state is restored, the elements are read, and checked again
once each is read, and Mojo then fails SIMD's constraint of one
element: `noMatchingInit` $`\mathsf{Int}`, or $`t` for an initializer of
$`t`; a method or an operator with several overloads keeps
`noMatchingInit` $`\mathsf{Int}`, since the literal fits the overload
that takes an $`\mathsf{Int}` and fails once it is chosen. In the
instantiation phase it never returns. The other phases skip that
failure: there the literal passes once its elements are typed. A literal among
the elements is typed with them, and not again when they are read (`typedAhead`).
:::

```pins
MojoGrimoire.Check.iterableFits 3687015029470469085

MojoGrimoire.Check.literalElem 12684696581231208922

MojoGrimoire.Check.emptyFirst 11762349035169433525

MojoGrimoire.Check.holdsEmpty 6266381277372910376

MojoGrimoire.Check.iterableLiteralTy 9910815263456089280

MojoGrimoire.Check.callForm 5664960985375944046

MojoGrimoire.Check.RangeArgs 8402139061568831157

MojoGrimoire.Check.RangeArgs.append 9469465249604005915

MojoGrimoire.Check.wrongIntLiteral 13991869654845966441

MojoGrimoire.Check.rejectIntLiteral 16009155653110922701

MojoGrimoire.Check.typedAhead 8401984736832059244

MojoGrimoire.Check.checkConstantIndex 17214286100711465368

MojoGrimoire.Check.fixedLength 3252557218340956237
```
