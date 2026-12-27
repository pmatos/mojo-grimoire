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

:::readable MojoGrimoire.Check.arityMisfit
*Argument count.* When the number of arguments differs from the number
of parameters, the call reports the mismatch according to its fit.
:::

:::readable MojoGrimoire.Check.Fit MojoGrimoire.Check.Fit.misfit MojoGrimoire.Check.callFit MojoGrimoire.Check.lateFnConversion MojoGrimoire.Check.numberIndex MojoGrimoire.Check.expectArg MojoGrimoire.Check.expectBound MojoGrimoire.Check.literalOnly MojoGrimoire.Check.staticArg
*Definition: how a call reports a misfit.* A call of a function or a method
reports an argument that does not fit its parameter by the error itself: a
type mismatch, a wrong number of arguments, a value that is not a place or
a place that may not change passed `mut`. When the parameter is mutable only by
its origin, `[o: MutOrigin]`, such a value or place is a type mismatch. An initializer of the type $`t`
reports every such misfit as `noMatchingInit` $`t`, since Mojo
tries every initializer and reports only that none fits. A view for an `Optional` of
views with another origin is a `typeMismatch`, since it is converted first. For a struct,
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
fit, since it does not convert to a place. A `mut` parameter that takes any
writer is bound to a place of any type that conforms to `Writer`. A parameter that takes only
a literal, the fill of a padding method or the argument of a literal's
`__add__` called by name, gives `typeMismatch` for any argument whose
type is not a literal's (`literalOnly`, `staticArg`). A number of no
integer type, or a vector, as the index of a list, an array, a range or a view, or as the offset of a
pointer, is `violatedConstraint`, found at instantiation (`numberIndex`).
Widening a convention or adding `raises` still gives a type
mismatch after selection. Other differences are misfits.
:::

:::readable MojoGrimoire.Check.literalCallee MojoGrimoire.Check.elemParams
*Definition: the elements of an array literal.* The elements of an array
literal with no written type are checked as the arguments of its
initializer, one per element, and each is taken by value (`elemParams`). That initializer has a name no declaration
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

:::readable MojoGrimoire.Check.requireMutable MojoGrimoire.Check.requireMutableArg MojoGrimoire.Check.requireLane (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.rangeIndexBase.indexed)
*Definition: requiring a place that may change.* A place that is assigned
to or passed `mut` must be one the function may change, and not reached
through $`q\,\hat{}`: Mojo borrows $`q` there as a value that
cannot be changed. Passed `mut` to an initializer, such a place is
reported as the initializer's misfit. A computed range element cannot
supply a mutable argument. For an integer lane, even one of a range
element, match its type first (`requireLane`): whether it may change is asked only
when it is stored back, once the call matches. So `inc(n[0], "x")` with a
read-only `n` is the misfit of its second argument.
:::

:::readable MojoGrimoire.Check.VarState.assignableView MojoGrimoire.Check.requirePassedMut
*Definition: a view passed `mut`.* A `mut` parameter that takes a view may be
assigned another one. So it takes a variable that may be: a local one, or a `var` or
`mut` parameter, whatever the elements that the view shows allow. A `read` or `ref`
parameter is `immutablePlace`, and so is a reference to a `ref` one.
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
An origin in a type that names no variable in scope is `unknownVariable` too.
:::

:::readable MojoGrimoire.Check.calleeFit
*Rule: a method called by its name.* `S.m(x, y)` fits as a call of a function with the parameters of `m` does.
:::

```pins
MojoGrimoire.Check.arityMisfit 183623437602831817

MojoGrimoire.Check.Fit 3562491815330964113

MojoGrimoire.Check.extendShape 3704408080658960761

MojoGrimoire.Check.extendParams 11275979340126317544

MojoGrimoire.Check.extendConversion 15014488049660313828

MojoGrimoire.Check.Fit.misfit 10491800967813019388

MojoGrimoire.Check.literalCallee 8810500980489681930

MojoGrimoire.Check.expectArg 7401228074684275463

MojoGrimoire.Check.temporaryPassedMut 9174433659149170705

MojoGrimoire.Check.passValue 6286353536102490153

MojoGrimoire.Check.notPlaceError 18065505512673640015

MojoGrimoire.Check.rejectTypeName 16908376183118789929

MojoGrimoire.Check.expectBound 9136965665920509447

MojoGrimoire.Check.lateFnConversion 6386265134472807737

MojoGrimoire.Check.rejectHiddenIndex 14552154963137795440

MojoGrimoire.Check.bindsSourceName 11252559561738792655

MojoGrimoire.Check.requireMutable 7826170288325141847

MojoGrimoire.Check.requireMutableArg 5768506084584153655

MojoGrimoire.Check.VarState.assignableView 17972761681998185310

MojoGrimoire.Check.requirePassedMut 920056969808702710

MojoGrimoire.Check.rangeIndexBase 9264944186971339563

MojoGrimoire.Check.rangeIndexBase.indexed 14746953453833084920

MojoGrimoire.Check.rejectHiddenBase 16440969006883732114

MojoGrimoire.Check.typeName 1464303115138656191

MojoGrimoire.Check.staticArg 4945165691095300610

MojoGrimoire.Check.literalOnly 3415578533250083149

MojoGrimoire.Check.numberIndex 9956735939852030618

MojoGrimoire.Check.callFit 2314261380086323579

MojoGrimoire.Check.elemParams 18206828238652434337

MojoGrimoire.Check.calleeFit 1967051530547729505

MojoGrimoire.Check.requireLane 17794886571562666365
```
