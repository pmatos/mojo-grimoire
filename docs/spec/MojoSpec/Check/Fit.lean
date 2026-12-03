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

:::moduleDocs (fingerprint := "8033830113043653893")
:::

How a call reports an argument that does not fit its parameter (#46).

A function or a method reports the misfit itself: a type mismatch, a wrong
number of arguments, or a place that may not change passed `mut`, which a
temporary passed `mut` is too (#81). An initializer reports every misfit as
`noMatchingInit` of its type, since the compiler tries each initializer
and reports only that none fits: a construction `S(…)`, and a literal that
initializes the list or array expected where it stands, and `List[u](e)`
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
(`MojoGrimoire.Check.Methods`).

With one argument, `List[u](e)` copies the elements of a list or an array
of `u`, which can be copied (#103): `e` is passed by `ref`, as `len` takes
its list, and a mutable place passed so may be changed. `List[u](range(…))`,
when neither the program nor a variable in scope is named `range`, takes
one to three `Int`s, read as `read` arguments, and needs `u` to be `Int`;
any misfit is `noMatchingInit` (#121). Its errors come in the compiler's
order of passes: typing errors in any argument first, then the misfits of
`range`, then uses of uninitialized or invalidated values, then a literal
of `Int`s of the wrong length, then a constant index out of range. Between
a literal and a constant index into an array the compiler's order depends
on the optimization level and is left undefined, and the model reports the
literal first, `-O0`'s order (#331); otherwise the compiler's order is
tiered more finely, which is left to #339. Anywhere
else `range` is an unknown function, and a string literal outside `print`
is `stringOutsidePrint`; the driver finds such a program outside the
subset before the checker runs (`MojoGrimoire.Parse.Subset`, #180).

:::readable MojoGrimoire.Check.Fit MojoGrimoire.Check.Fit.misfit MojoGrimoire.Check.expectArg (fingerprint := "15738289546311638140")
*Definition: how a call reports a misfit.* A call of a function or a method
reports an argument that does not fit its parameter by the error itself: a
type mismatch, a wrong number of arguments, a value that is not a place or
a place that may not change passed `mut`. An initializer of the type $`t`
reports every such misfit as `noMatchingInit` $`t`, since the compiler
tries every initializer and reports only that none fits (#46). A method
or an operator $`m` with several overloads reports it, a wrong number of
arguments included, as `noMatchingMethod` $`m`, for the same reason
(#88). An argument whose type is not its parameter's is such a misfit.
:::

:::readable MojoGrimoire.Check.temporaryPassedMut (fingerprint := "15237807594116526412")
*Definition: a temporary passed `mut`.* A temporary passed `mut`, a
literal, a call's result, a construction, an operation or a transfer, is
$`\mathsf{immutablePlace}`, a value that may not change, as the compiler
reports it (#81). It has no place, so the error names the callee.
:::

:::readable MojoGrimoire.Check.passValue (fingerprint := "7274601489511794137")
*Rule: passing a value.* A value that is not a place may not be passed
`out` or `deinit`, nor `mut`, which is a temporary passed `mut` and a
misfit of the call.
:::

:::readable MojoGrimoire.Check.notPlaceError (fingerprint := "5501054228397729417")
*Definition: a value passed `mut`.* A value that is not a place, passed
`mut`, is a temporary passed `mut`, $`\mathsf{immutablePlace}`. A
subscript of a struct that Mojo reads late, passed `mut`, such as the receiver of an operator method that takes
`mut self`, is $`\mathsf{notAList}` of its struct, as is any subscript
of a struct used as a place beyond reading and assigning it, whose
write-back is not yet modelled (#198). Either is reported as the call's
fit says.
:::

:::readable MojoGrimoire.Check.iterableFits (fingerprint := "17866204432643165276")
*Rule: a source of $`\mathsf{List}[u](e)`.* The one argument of
$`\mathsf{List}[u](e)` fits the initializer of `List` from any iterable
when its type is a list or an array of $`u`, and $`u` can be copied,
explicitly or implicitly (#103). Any other type fits no initializer, and
is `noMatchingInit` $`\mathsf{List}[u]`.
:::

:::readable MojoGrimoire.Check.rejectHidden (fingerprint := "3061063770040030119")
*Rule: a hidden type.* A type in which a variable hides a name is
`valueAsType` of the name: the type of a declared variable, before any
other error of its declaration, and that of $`\mathsf{List}[u](\ldots)`,
before its arguments are checked, as the compiler does (#193).
:::

:::readable MojoGrimoire.Check.literalElem (fingerprint := "10361419412845338351")
*Definition: a literal of an expected type.* A literal of $`n` elements
whose type $`t` is expected where it stands must have a list or an array
type of an element type $`u` a variable may have (`declarableTy`),
otherwise `valueAsType` when a variable hides a name in $`t`, and an array type must have the size
$`n`. A size that differs does not fit: an initialization of $`t` reports
it as `noMatchingInit` $`t`, and a conversion for a function's parameter
as a type mismatch.
:::

:::readable MojoGrimoire.Check.emptyFirst (fingerprint := "11238703264984131269")
*Definition: a literal with no type.* A literal with no type expected is
empty, or its first element is such a literal, at any depth. Passed to
`len`, it has no type, and fits no overload (#341).
:::

:::readable MojoGrimoire.Check.holdsEmpty (fingerprint := "4627947249144395118")
*Definition: a literal that holds an empty one.* A literal is empty, or
one of its elements is a literal that holds an empty one, at any depth.
With no type expected, it has no type of its own (#341).
:::

:::readable MojoGrimoire.Check.iterableLiteralTy (fingerprint := "6744732323666495849")
*Definition: the type of a literal argument of $`\mathsf{List}[u](e)`.*
Given the type of each element of a literal with no type expected, the
literal is an array of the type of its first element, which must be a
type a variable may have. The compiler infers that type while it looks
for an initializer, so a literal with no elements, or an element of
another type, fits no initializer: `noMatchingInit`
$`\mathsf{List}[u]` (#103). The places that the elements are read from
are checked again once every element is evaluated.
:::

:::readable MojoGrimoire.Check.holdsStrOrRange MojoGrimoire.Check.holdsStrOrRangeList (fingerprint := "12432617082914872217")
*Definition: an argument the model cannot type.* An expression holds a
string or a call of the standard library's `range` when it is one, or a
literal or an operator holds one at any depth; a function of the program
named `range` is no such call. Such an argument of the standard library's `range`
fits none of its forms (#121).
:::

:::readable MojoGrimoire.Check.RangeArgs MojoGrimoire.Check.RangeArgs.append (fingerprint := "18106920273850531528")
*Definition: what reading the arguments of a range finds.* Reading the
arguments of `range`, once they are typed, records the errors of the
instantiation phase in the order the model reports them (#331): whether a
nested literal of $`\mathsf{Int}`s of the wrong length fails when the call
is instantiated, then the first constant index out of range. It also
records the places each argument read without an error reads late, with
its mark. Two records join, the first's errors first.
:::

:::readable MojoGrimoire.Check.rangeList (fingerprint := "8488394887846765671")
*Rule: $`\mathsf{List}[u](\mathsf{range}(e^*))`.* The arguments of
`range` are typed first, and the state that typing leaves is dropped.
An argument that fits no form of `range`, no argument or more than three,
or $`u` other than $`\mathsf{Int}` is `noMatchingInit`
$`\mathsf{List}[u]`. Then the arguments are read, and the errors of the
later passes come in the compiler's order of passes: a use of an
uninitialized or invalidated value, the places read late checked again, a
literal of $`\mathsf{Int}`s of the wrong length, `noMatchingInit`
$`\mathsf{List}[u]`, then a constant index out of range (#121). Between
the literal and a constant index into an array, the compiler's order
depends on the optimization level and is left undefined, and the model
reports the literal first (#331). The call gives a $`\mathsf{List}[\mathsf{Int}]`.
Each phase finds only its own pass's errors: the uses and the reads late
are the flow phase's, and the literal and the constant index the
instantiation phase's.
:::

:::readable MojoGrimoire.Check.wrongIntLiteral MojoGrimoire.Check.rejectIntLiteral (fingerprint := "2003228610141089006")
*Rule: a literal of the wrong length where an $`\mathsf{Int}` is
expected.* A literal $`[e^*]_{\mathsf{Int}}` of any length but 1, which
`wrongIntLiteral` picks out, fits no initializer of $`\mathsf{Int}`,
which is $`\mathsf{SIMD}[\mathsf{int}, 1]` (#153, #154). The compiler
types its elements before it reads any. So each element is typed first,
in the type phase, which finds no error of a later phase. The first element that is no $`\mathsf{Int}`, nor such
a literal of $`\mathsf{Int}`s, is a misfit, reported before any element
is read: by a function or a method, which converts the literal, as a type
mismatch, and by an initializer of $`t` as `noMatchingInit` $`t`. With no
misfit, the state is restored, the elements are read, and checked again
once each is read, and the compiler then fails SIMD's constraint of one
element: `noMatchingInit` $`\mathsf{Int}`, or $`t` for an initializer of
$`t`; a method or an operator with several overloads keeps
`noMatchingInit` $`\mathsf{Int}`, since the literal fits the overload
that takes an $`\mathsf{Int}` and fails once it is chosen (#169). In the
instantiation phase it never returns. The other phases skip that
failure: there the literal passes once its elements are read.
:::
