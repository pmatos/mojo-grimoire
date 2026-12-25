import VersoManual
import MojoGrimoire.Parse.Compared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Compared`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Expected types of literals: readable blocks" =>

:::moduleDocs
:::

The types that inference expects of literals, and of a literal compared
with an array or a list.

A literal compared with an array or a list is converted to that operand's
type, as validation's `MojoGrimoire.Check.literalFits` decides from the
forms of its elements. Inference infers the literal once, with no type
expected, so that an operator or a call of a struct in it is a call of
the method it calls, and finds the fit from the forms of what results,
as validation finds it from the same forms (`TyEnv.leafTy`). A literal
that fits then takes that type: inference gives each literal in it the
type expected of it (`TyEnv.retype`), as it would have, had it expected
that type from the start, without inferring the rest of it again.
A comparison with a literal that holds a place whose value is not
implicitly copyable is not converted: each operand keeps the type it
has on its own (`TyEnv.heldCopy`), as validation checks it, unless the
fit decides which error comes first.

:::readable MojoGrimoire.Parse.openLiteralTy MojoGrimoire.Parse.elemExpected
*Definition: expected types.* A literal expected to have a list type or an
array type has that type, which validation compares with its elements;
otherwise its elements decide. Its elements are expected to have its
element type.
:::

:::readable MojoGrimoire.Parse.foldable
*Definition: a literal that stays.* An expression made only of literals,
negations, inversions, `not` and binary operators, or of a literal
$`[e]_{\mathsf{Int}}` of one, reads no place and calls nothing. A literal
$`[e]` of type $`\mathsf{Int}` that holds one stays a literal, so that
no index is computed from it, as Mojo computes none.
:::

:::readable MojoGrimoire.Parse.listElement
*Definition: an element that a literal copies.* A literal $`[e]` of type
$`\mathsf{Int}` whose element is an element of a list, $`p[i]`, stays a
literal too. It is a new value, built when its operation loads its
operands, which copies the element then: a late getter that changes the
list later in the operation does not invalidate it.
:::

:::readable MojoGrimoire.Parse.placeIndex
*Definition: the index of a place.* In the index of a place, such a
literal becomes its element, as any other singleton does: an index is
part of its place, located when the place is, so in
`k[[xs[i]]][inc(i)] += 1` the element is read before `inc` changes `i`.
:::

:::readable MojoGrimoire.Parse.showable MojoGrimoire.Parse.boundLiteral
*Rule: a literal where a view is expected.* A list literal passed to a
parameter that takes a view, as in `f([1, 2])`, makes a list that lives as
long as the view, which shows all of its elements. It needs an element, and
each element must fit (`showable`): it has the type that the view shows, once
an integer or a floating-point literal has taken a number type, or it is a
quoted literal where a `String` is shown. Where a list or a struct is shown,
the element has that type by itself, so `[[1], [2]]`, a literal of arrays,
shows no lists, and `[1, None]` no optional values. A view that must be able
to change its elements takes no literal. Nor does a variable: `var a: Span[Int, _] = [1, 2]`
and the assignment `a = [1, 2]` are `noMatchingInit` (`boundLiteral`).
:::

:::readable MojoGrimoire.Parse.literalResult
*Rule: literal formation.* An explicit literal annotation takes precedence
over its expected type. An open literal expected to have a list or array
type takes that annotation, and each element is expected to have its
element type. One expected to have a type of vectors makes a vector of its
elements (`vectorOfLanes`). One with a float literal, expected to have type
$`\mathsf{Bool}`, is `noMatchingInit` (`floatsForBool`). Otherwise the annotation stays open; the first element's type
and the number of elements determine the inferred array type, whose
elements are of type `String` when the first is a quoted literal. Beside a
typed number its integer literals take that type (`mergedElems`). Without the
first element's type the result has no inferred type.

An open literal expected to have type $`\mathsf{Int}` expects an
$`\mathsf{Int}` of every element. A singleton whose element has that type
becomes the element itself, except that a `foldable` element or a
`listElement` stays inside
an $`\mathsf{Int}` literal, and so does any element on the left of an
operator (`TyEnv.binary`). A singleton whose element has another type
stays open and has the inferred array type of that element, if known.
Other lengths stay annotated $`\mathsf{Int}` for validation to reject.
A singleton expected to have another number type becomes that number when
its element is a constant of the type, and stays a literal otherwise.
These rules apply both when expressions first receive their types and
when a comparison gives an open literal a new expectation.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeResult MojoGrimoire.Parse.TyEnv.iterationType MojoGrimoire.Parse.TyEnv.methodResult (pin := MojoGrimoire.Parse.rangeElement) (pin := MojoGrimoire.Check.iterationResult) (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Element type.* The first argument gives the scalar type, through
the first element of any open literals around it. A Boolean argument
gives a range of Booleans for typing the surrounding expression.
This includes an element taken by `next` or `__next__`, or read
by the range getter. A length always has type `Int`.
The numeric constraint applies at instantiation. A call with the
wrong number of bounds has no result type. A method of a range
called with the wrong number of arguments also supplies no type
for a later access, so the call's own error stands.
Calling `iter` or `next` on a range gives the type of the range or
its element, respectively. Neither supplies a type for the result of
a malformed range call.
:::

:::readable MojoGrimoire.Parse.TyEnv.leafTy MojoGrimoire.Parse.rangeElement MojoGrimoire.Parse.TyEnv.literalFit MojoGrimoire.Parse.TyEnv.heldCopy MojoGrimoire.Parse.converts (pin := MojoGrimoire.Check.declaredResult)
*Rule: the fit of a compared literal.* The literal is inferred once with
no type expected, so that an operator or a call of a struct in it is a
call of the method it calls. An element of it then has the type its form
gives, as validation's `operandTy` gives it: a literal's constant, a
place's declared type, a named function's type, a function value call's
result, the result of a call or a method call that the
program declares, a method named as inference names it
(`MojoGrimoire.Check.sizedMethodName`), and a built-in operator's result,
which for arithmetic is the type of its left operand.
Inversion uses the type given by the operand's form. The type of two
operands of $`\mathsf{and}` or $`\mathsf{or}` that have the same tested
type (`MojoGrimoire.Check.testedSame`) is that type, where a quoted
literal counts as a `String`. A quoted literal has its own type. A list
literal, a call of
a name that a variable hides, and a call the program does not declare,
apart from `String` and its methods, `len`, `range`, `iter` and `next`, have none. A range's form follows the
number of arguments. The first bound determines the scalar type, any
number type or $`\mathsf{Bool}`.
From these, a literal fits the type of the operand
it is compared with or not, as validation decides it
(`MojoGrimoire.Check.literalFits`), when the comparison converts a
literal to it, on the left only when the comparison conforms
(`MojoGrimoire.Check.convertsTo`). A comparison with a literal that
holds a place whose value is not implicitly copyable, as validation's
`MojoGrimoire.Check.heldCopy` finds it, is not converted, unless the fit
decides which error comes first, as `MojoGrimoire.Check.keepsBefore`
decides it.
:::

:::readable MojoGrimoire.Parse.TyEnv.retype MojoGrimoire.Parse.TyEnv.retypeList MojoGrimoire.Parse.TyEnv.compared
*Rule: a compared literal's type.* A literal that fits the type $`t` of
the operand it is compared with takes $`t`, and so does one on the right
of $`==` or $`!=` of a list whose fit is not known. Inference does
not infer it again: it gives each literal in it the type expected of it,
as the rules of literals say, and the elements that are no literals stay
as inferred, since no type is expected of them. Otherwise the literal
keeps what inference gave it with no type expected.
:::

:::readable MojoGrimoire.Parse.TyEnv.indexCall
On a list, `xs.index(v, start, None)` has the same bounds as
`xs.index(v, start)`. Any expression of type `None` supplies the same
stop but still runs before the search.
:::

:::readable MojoGrimoire.Parse.TyEnv.printArg
A literal passed to the standard library's `print` or `String` takes its element
type from the first element. A later literal that fits takes that type,
including at nested levels. In `print([List[Int](), []])`, both elements
are empty lists of integers. In `print([1, []])`, the second element
must initialize an `Int`. An argument that cannot take the required type
leaves the argument pack unresolved. So does a bound method such
as `xs.index`, `s.upper`, `s.strip` or `"ab".find`. An error in the receiver comes first.
The arguments of `print` expect no type, so `.a` there is a `typeMismatch`, and so are braces
with names, once what they hold is read.
:::

:::readable MojoGrimoire.Parse.lenConverted
*Definition: a literal converted for `len`.* Given the form and the type
of the first element of a literal passed to `len`, and a way to infer
its other elements given the types expected of them, the literal is
$`\mathsf{Array}[t, n]` of the first element's type $`t`, with $`t`
expected of each other element. When the first element has no
type, as an empty literal, the literal stays open and nothing is
expected of the others.
:::

:::readable MojoGrimoire.Parse.literalArg MojoGrimoire.Parse.indexArg
*Definition: a literal argument.* Given the form that inference gave a
literal passed to a parameter, with the parameter's type expected, the
argument is that form; when the parameter is `mut` or `ref` and the
literal became an $`\mathsf{Int}`, it is put back in a literal, so that
it stays a temporary. It infers nothing itself, and its callers pass it
only the form of a literal. The index of a struct's subscript is such an
argument of its getter (`indexArg`): `mi[[ys[0]]]`, whose getter takes
its $`\mathsf{Int}` `ref`, passes a temporary, not `ys[0]`, and so does
`mi[[ys[0]]] = v` to the setter, whatever the setter takes.
:::

:::readable MojoGrimoire.Parse.literalsInTurn
*Definition: literals read in turn.* In a call of a list method, an
argument `[e]` whose $`\mathsf{Int}` `e` is a place, or a call that returns
a reference, stays a literal when an argument holds a subscript read late,
as the two are read in turn.
:::

:::readable MojoGrimoire.Parse.TyEnv.nestedInList MojoGrimoire.Parse.TyEnv.listSource
*Rule: the literal in $`\mathsf{List}[u](e)`.* When the first element of the literal $`e` is a
$`u`, its other elements are expected to be one as well, so a nested literal among
them is typed as a $`u`. In any other case the elements are typed on their own. A
transfer as the argument, or as that of $`p.\mathsf{\_\_init\_\_}(e)` on a list
$`p`, is borrowed.
:::

```pins
MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864

MojoGrimoire.Check.iterationResult 12211267176712237581

MojoGrimoire.Parse.TyEnv.iterationType 6584004963328358353

MojoGrimoire.Parse.TyEnv.methodResult 5696797831793574887

MojoGrimoire.Check.declaredResult 5992515401720121925

MojoGrimoire.Parse.TyEnv.rangeResult 12736215561547910763

MojoGrimoire.Parse.rangeElement 8715399891995143320

MojoGrimoire.Parse.TyEnv.indexCall 7735411568381139287

MojoGrimoire.Parse.TyEnv.printArg 4285215209964433364

MojoGrimoire.Parse.openLiteralTy 1104153350109229787

MojoGrimoire.Parse.elemExpected 15366891041196042481

MojoGrimoire.Parse.foldable 15250810531883105228

MojoGrimoire.Parse.literalResult 9702297615985400349

MojoGrimoire.Parse.showable 709813700482485113

MojoGrimoire.Parse.boundLiteral 6735693844699325527

MojoGrimoire.Parse.TyEnv.leafTy 2455345501254837879

MojoGrimoire.Parse.TyEnv.literalFit 5557833717504857932

MojoGrimoire.Parse.TyEnv.heldCopy 8111955898045883761

MojoGrimoire.Parse.converts 9795549199572113253

MojoGrimoire.Parse.TyEnv.retype 6878470018657567332

MojoGrimoire.Parse.TyEnv.retypeList 10020342036516351241

MojoGrimoire.Parse.TyEnv.compared 9335837640776738797

MojoGrimoire.Parse.lenConverted 14015961144522877254

MojoGrimoire.Parse.literalArg 12719832486384573227

MojoGrimoire.Parse.literalsInTurn 1102379074063113447

MojoGrimoire.Parse.indexArg 3493517567224267492

MojoGrimoire.Parse.listElement 15172755404358461203

MojoGrimoire.Parse.placeIndex 5412627129375237891

MojoGrimoire.Parse.TyEnv.nestedInList 15180196400156897782

MojoGrimoire.Parse.TyEnv.listSource 10709564195505792271
```
