import VersoManual
import MojoGrimoire.Check.Fit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Fit`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Arguments that do not fit: readable blocks" =>

:::moduleDocs
:::

How a call reports an argument that does not fit its parameter.

A function or a method reports the misfit itself: a type mismatch, a wrong
number of arguments, or a place that may not change passed `mut`, which a
temporary passed `mut` is too. An initializer reports every misfit as
`noMatchingInit` of its type, since Mojo tries each initializer
and reports only that none fits: a construction `S(…)`, a literal that
initializes the list or array expected where it stands once each of its
elements converts to the list's elements (an element that does not is a
type mismatch, `MojoGrimoire.Check.LiteralConvert`), and `List[u](e)`
from a source that is not a list or an array of `u` that can be copied,
or from `range(…)` with arguments that fit no form of `range`. A
literal passed to a function or a method is converted to its parameter's
type, and Mojo reports one that does not fit, also inside it, as a
type mismatch; a literal with no type that is or holds an empty literal
fits no type but a list or an array. A literal with no expected type takes the type of its
elements, and an element that differs from the first is a type mismatch
too. A literal of type `Int`, which inference keeps only for `[e]` of one
`Int` element made of literals and operators, or passed `mut` or `ref`,
has the type of `e`; passed so, what `e` is read from is read late,
as an operand. One of any other length where an `Int` is expected fits
nowhere (`rejectIntLiteral`): an element that is no `Int` fits
no initializer, or is a type mismatch where the literal is converted; else
it is `noMatchingInit` once its elements are read. A method or an
operator with several overloads reports every misfit as
`noMatchingMethod`, a wrong number of arguments included
(`MojoGrimoire.Check.Methods`).

With one argument, `List[u](e)` copies the elements of a list or an array
of `u`, which can be copied: `e` is passed by `ref`, as `len` takes
its list, and a mutable place passed so may be changed. `List[u](range(…))`,
when neither the program nor a variable in scope is named `range`, takes
one to three `Int`s, read as `read` arguments, and needs `u` to be `Int`;
any misfit is `noMatchingInit`. Its errors come in Mojo's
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

:::readable MojoGrimoire.Check.arityMisfit
*Argument count.* When the number of arguments differs from the number
of parameters, the call reports the mismatch according to its fit.
:::

:::readable MojoGrimoire.Check.Fit MojoGrimoire.Check.Fit.misfit MojoGrimoire.Check.callFit MojoGrimoire.Check.lateFnConversion MojoGrimoire.Check.numberIndex MojoGrimoire.Check.expectArg MojoGrimoire.Check.expectBound MojoGrimoire.Check.literalOnly MojoGrimoire.Check.staticArg
*Definition: how a call reports a misfit.* A call of a function or a method
reports an argument that does not fit its parameter by the error itself: a
type mismatch, a wrong number of arguments, a value that is not a place or
a place that may not change passed `mut`. An initializer of the type $`t`
reports every such misfit as `noMatchingInit` $`t`, since Mojo
tries every initializer and reports only that none fits. For a struct,
the error names the declared type even when the argument fails to
convert after selection of the fieldwise initializer. A method
or an operator $`m` with several overloads reports it, a wrong number of
arguments included, as `noMatchingMethod` $`m`, for the same reason.
A collection conversion that fails after selection of an `extend`
overload gives `typeMismatch` instead. The method name is the one
written in the call, including
`extend` for all three of its overloads. An argument whose type is not its parameter's, and does not convert to it
as a function value converts to another function type (`fnConverts`), is
such a misfit, except where a function name could convert but a value
cannot (`lateFnConversion`). A quoted literal converts to `String`
(`converts`). Differences in nested names, adding `raises`
and changing a read parameter to `mut` or `var` give `typeMismatch` once
every other argument fits. A place or a
returned reference bound to a `mut` or `ref` parameter fits when its type
differs only in the names of the parameters of functions in it, at any
depth, including in collection elements. Array lengths must agree. A
value of a literal's type bound to a `mut` `String` parameter does not
fit, since it does not convert to a place. A parameter that takes only
a literal, the fill of a padding method or the argument of a literal's
`__add__` called by name, gives `typeMismatch` for any argument whose
type is not a literal's (`literalOnly`, `staticArg`). A number of no
integer type as the index of a list, an array or a range is `violatedConstraint`,
found at instantiation (`numberIndex`).
Widening a convention or adding `raises` still gives a type
mismatch after selection. Other differences are misfits.
:::

:::readable MojoGrimoire.Check.literalCallee
*Definition: the elements of an array literal.* The elements of an array
literal with no written type are checked as the arguments of its
initializer, one per element. That initializer has a name no declaration
can have, so a function, a method or a struct named `Array` is never
taken for it.
:::

:::readable MojoGrimoire.Check.extendShape MojoGrimoire.Check.extendParams MojoGrimoire.Check.extendConversion
*Rule: selecting an `extend` overload.* Compare the source and target
collections through lists, arrays and function parameters and results.
Array lengths and parameter counts must agree. Both overloads ignore
function parameter names during selection. The list overload also
allows adding `raises` and changing a read parameter to `mut` or `var`.
After selection, different collection element types give `typeMismatch`.
Differences that prevent selection give `noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.requireMutable MojoGrimoire.Check.requireMutableArg (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Definition: requiring a place that may change.* A place that is assigned
to or passed `mut` must be one the function may change, and not reached
through $`q\,\hat{}`: Mojo borrows $`q` there as a value that
cannot be changed. Passed `mut` to an initializer, such a place is
reported as the initializer's misfit. A computed range element cannot
supply a mutable argument. For an integer lane, even one of a range
element, match its type before checking the write-back.
:::

:::readable MojoGrimoire.Check.temporaryPassedMut
*Definition: a temporary passed `mut`.* A temporary passed `mut`, a
literal, a call's result, a construction, an operation or a transfer, is
$`\mathsf{immutablePlace}`, a value that may not change, as Mojo
reports it. It has no place, so the error names the callee.
:::

:::readable MojoGrimoire.Check.passValue
*Rule: passing a value.* A value that is not a place may not be passed
`out` or `deinit`, nor `mut`, which is a temporary passed `mut` and a
misfit of the call.
:::

:::readable MojoGrimoire.Check.notPlaceError
*Definition: a value passed `mut`.* A value that is not a place, passed
`mut`, is a temporary passed `mut`, $`\mathsf{immutablePlace}`. A
subscript of a struct that Mojo reads late, passed `mut`, such as the
receiver of an operator method that takes `mut self`, is the temporary
that its setter stores back (`lateMutArg`) when its receiver is a place,
and otherwise $`\mathsf{notAList}` of its struct. Either error is
reported as the call's fit says. An empty literal that writes its list type,
$`\mathsf{List}[u]()`, reports a hidden or undeclared name in $`u` first
(`rejectTypeName`), before it is a temporary passed `mut`.
:::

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

:::readable MojoGrimoire.Check.rejectTypeName MojoGrimoire.Check.rejectHiddenIndex MojoGrimoire.Check.rejectHiddenBase (pin := MojoGrimoire.Check.bindsSourceName) (pin := MojoGrimoire.Check.typeName)
*Rule: a type that names no type.* An unnamed parameter after a named
one gives `invalidType` first. A type in which a variable hides a name
is `valueAsType` of the name, and a type that names a struct the program
does not declare is `unknownVariable`: the type of a declared variable,
before any other error of its declaration, and that of
$`\mathsf{List}[u](\ldots)`, before its arguments are checked.
When a variable, including a loop counter, hides the name `List` or
`Array`, a type-shaped subscript in an expression has its own error.
This error precedes the surrounding binding or conversion, including
when a further subscript or field follows the first.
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
:::

:::readable MojoGrimoire.Check.wrongIntLiteral MojoGrimoire.Check.rejectIntLiteral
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
failure: there the literal passes once its elements are read.
:::

```pins
MojoGrimoire.Check.arityMisfit 10957337802406929653

MojoGrimoire.Check.Fit 11003472406119733517

MojoGrimoire.Check.extendShape 15386090718510733391

MojoGrimoire.Check.extendParams 12369261621322624667

MojoGrimoire.Check.extendConversion 6687738883287137305

MojoGrimoire.Check.Fit.misfit 7386087707510057582

MojoGrimoire.Check.literalCallee 2275288844265913462

MojoGrimoire.Check.expectArg 7827824704594887628

MojoGrimoire.Check.temporaryPassedMut 15237807594116526412

MojoGrimoire.Check.passValue 8752791695123048309

MojoGrimoire.Check.notPlaceError 17970526877612056090

MojoGrimoire.Check.iterableFits 1464918234457486496

MojoGrimoire.Check.rejectTypeName 14807707378899194065

MojoGrimoire.Check.literalElem 3223351860025815035

MojoGrimoire.Check.emptyFirst 14604428925874195855

MojoGrimoire.Check.holdsEmpty 14671322226051994084

MojoGrimoire.Check.iterableLiteralTy 971489590418814165

MojoGrimoire.Check.callForm 5828293696070052712

MojoGrimoire.Check.RangeArgs 8402139061568831157

MojoGrimoire.Check.RangeArgs.append 4917043270720500079

MojoGrimoire.Check.wrongIntLiteral 8315793700421292500

MojoGrimoire.Check.rejectIntLiteral 2165477937587702717

MojoGrimoire.Check.expectBound 11521396089772970675

MojoGrimoire.Check.lateFnConversion 14240115337639807620

MojoGrimoire.Check.checkConstantIndex 14322305353298654788

MojoGrimoire.Check.fixedLength 10707441170040759243

MojoGrimoire.Check.rejectHiddenIndex 11366079808930132937

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Check.requireMutable 3665794792439843375

MojoGrimoire.Check.requireMutableArg 2657344518700875863

MojoGrimoire.Check.rangeIndexBase 17347410196062887249

MojoGrimoire.Check.rangeIndexBase.indexed 14767458471996233956

MojoGrimoire.Check.rejectHiddenBase 14910366610952585953

MojoGrimoire.Check.typeName 9353255088449738543

MojoGrimoire.Check.staticArg 16769383557264459480

MojoGrimoire.Check.literalOnly 12931282516716757630

MojoGrimoire.Check.numberIndex 9557368629435253196

MojoGrimoire.Check.callFit 10890198704829448026
```
