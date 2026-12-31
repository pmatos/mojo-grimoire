import VersoManual
import MojoGrimoire.Parse.ConditionalTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a conditional expression" =>

:::moduleDocs
:::

A conditional expression has one type, whichever arm its condition chooses.

:::readable MojoGrimoire.Parse.ArmTy MojoGrimoire.Parse.ArmTy.ty MojoGrimoire.Parse.armTy?
*Definition: what an arm brings.* An arm is a literal of an integer, of a
floating-point number or of a string, with its value, a list literal with the type of its
first element, or a value of a type. A literal alone has its default type,
such as `Int` for `1`.
:::

:::readable MojoGrimoire.Parse.ArmTy.converts
*Definition: an arm that converts to the other.* An integer literal converts
to every number type and to a floating-point literal, which converts to an
integer literal in turn. A list literal converts to a list whose elements
have the type of its own, and to an array of as many. A literal of a number and
a number of the type of the lanes convert to a vector. A value converts to
another type as it does in a call, and a `SIMDLength` to a number type, which an integer literal
beside it does not ask for. A `StaticString` converts to a `String`, and a string literal to
a `StaticString`. Each converts to the `Optional` of what
it is, and `None` to every `Optional`.
:::

:::readable MojoGrimoire.Parse.mergedTy MojoGrimoire.Parse.ArmTy.alike MojoGrimoire.Parse.armExpected MojoGrimoire.Parse.joinViews MojoGrimoire.Parse.noList
*Rule: the type of a conditional.* Two arms that bring the same have the
type of either. Two literals bring the same when their values are equal, so
`1 if c else 1` is an `Int`. When exactly one arm converts
to the other, the conditional has the type of the other. When both or
neither do, and a type is expected to which both convert, it has that type,
as in `var o: Optional[Int] = 1 if c else None` and in
`var x: Float64 = 1 if c else 2`. Otherwise two literals of one kind have
their default type, so `1 if c else 2` alone is an `Int`, and any other
conditional is a `typeMismatch`, so `1 if c else 2.5` alone has no type. A view that only reads and one
that may change its elements give a view that only reads. A list literal
in an arm takes the type expected of the conditional, and where that is a text, a `Bool` or a struct that the
program declares, the conditional has no type. So does a member with no type
before it, `.a`, and so do braces, `{1, 2}`, which take the type of the other arm when none is expected. No
other arm is expected to have one.

The conditional then converts to the type expected of it as any value of its
type does. `var x: Float64 = 1 if c else 1` is a `typeMismatch`, because an
`Int` does not convert to a `Float64`.
Two pointers to one type of value give a pointer that may point to what either
does, and can change its target only when both can.
:::

:::readable MojoGrimoire.Parse.armBeside
*Rule: an arm that takes the type of the other.* Where nothing is expected of the
conditional, the arm `.a` is a member of the type of the other arm: in `var x = L.a if c else .b`
it is `L.b`. Braces make a value of that type in the same way: `S(1, 2) if c else {3, 4}` is an `S`. A number written out has a type of its own here, which has no members, so
`.a if c else 3` is an `unknownAttribute`. When both arms are of this form nothing gives them a
type, and the program is rejected with `caseWithoutType`. Two arms in braces have the types that they have alone.
:::

:::readable MojoGrimoire.Parse.functionArm? MojoGrimoire.Parse.armsTy
*Rule: functions as arms.* The name of a function has a type of its own, which tells the names and the default
values of its parameters. It converts to a type `def(…) thin`, but no value of such a type converts to it. So
beside another value it gives the conditional the type of that value. The names of two functions give a type when the
names and default values of their parameters agree, when only one of them may raise, or when a type is expected to which both
convert:

```
def f(a: Int): ...
def g(b: Int): ...

var h: def(Int) thin -> None = f if c else g
var k = f if c else g  # error
```
:::

:::readable MojoGrimoire.Parse.isFunction MojoGrimoire.Parse.nameable MojoGrimoire.Parse.mergedFunction MojoGrimoire.Parse.functionLiteral? MojoGrimoire.Parse.functionList?
*Rule: a list of functions.* The type of the elements of `[f, g, h]` grows from the left. The type so far and that of
the next element give the type of one of the two: either, if they are equal; the one that the other converts to, if only
one converts; and the one that is not the type of a name, if both do. Two names whose parameters have other names or default
values give no type, and neither do an instance of a generic function, such as `h[Int]`, and another function. Each element must then convert to the last type. Any other list of functions is a `typeMismatch`:

```
def f(a: Int): ...
def f1(a: Int): ...
def g(b: Int): ...

var l = [f, f1]
var k: List[def(Int) thin -> None] = [f, g]
var m = [f, g]  # error
```
:::

:::readable MojoGrimoire.Parse.truthTest
*Definition: the test of a condition.* The condition of a conditional is
tested as that of an `if` is: a value that is no `Bool` gives the result of
its `__bool__`, and one whose type has no such method is a `missingMethod`.
:::

:::readable MojoGrimoire.Parse.TyEnv.namesStorage MojoGrimoire.Parse.TyEnv.picked
*Rule: a conditional that is a reference.* An arm names storage when it is a
variable, a parameter, or a field of one of them at any depth. An element, a
`ref` binding, the variable of a `for`, the result of a call and a `read`
parameter whose value is passed in registers do not count. When both arms
name storage of one type, the conditional is a reference to the arm that the
condition chooses. So `(x if c else y) = v` assigns to `x` or to `y`, and
reading the conditional copies neither. One of the two arms may be a
transfer. It then moves nothing, and the place cannot change through the
conditional. With two transfers the conditional is a value.
:::

:::readable MojoGrimoire.Parse.pickedText MojoGrimoire.Parse.TyEnv.conditional
*Definition: reading a conditional.* Its three parts are read in the order
condition, first arm, second arm, and the first one without a type gives the
error. Where the rule above makes it a reference it is the choice between
the two places. Elsewhere it stays a conditional, with the type of its arms.
The choice between two places of a struct with an origin parameter keeps what its pointers may do.
:::

:::readable MojoGrimoire.Parse.misfitArms
*Rule: arms with nothing in common.* A conditional whose two arms have no common type is a
`typeMismatch`. One arm in braces that makes no value of the type of the other is `noMatchingInit`, as in
`2 if c else {1}`, where the number written out has no initializer. So is a list literal that would have to
become a value of a type other than a list or an array, the one expected or else that of the other arm, `"a" if c else [1]`,
whichever arm runs. When both arms name types, neither is a value, which is `typeAsValue`.
:::

:::readable MojoGrimoire.Parse.unchosen MojoGrimoire.Parse.unchosenArm? MojoGrimoire.Parse.TyEnv.namesSeveral
*Rule: overloaded names in a conditional.* In `x if c else y`, an arm that names several functions takes the one that
the expected type chooses. Where no type is expected, the other arm gives it. If both name several, or none
of them fits, the conditional is an error.
:::

```pins
MojoGrimoire.Parse.ArmTy 7722033421151984872

MojoGrimoire.Parse.ArmTy.ty 17064295628604679330

MojoGrimoire.Parse.armTy? 1616070531722816545

MojoGrimoire.Parse.ArmTy.converts 17038309318954542869

MojoGrimoire.Parse.mergedTy 3517879806272975599

MojoGrimoire.Parse.ArmTy.alike 5037837641021594073

MojoGrimoire.Parse.armExpected 8346253402765215453

MojoGrimoire.Parse.armBeside 14425778419810200421

MojoGrimoire.Parse.truthTest 18319633557194169452

MojoGrimoire.Parse.TyEnv.namesStorage 4182632393019395239

MojoGrimoire.Parse.TyEnv.picked 8164939392928784747

MojoGrimoire.Parse.TyEnv.conditional 3619347926579651750

MojoGrimoire.Parse.functionArm? 13327366558156344734

MojoGrimoire.Parse.armsTy 3917430377540852146

MojoGrimoire.Parse.isFunction 4523092312222132043

MojoGrimoire.Parse.nameable 16932237558254446856

MojoGrimoire.Parse.mergedFunction 10989792607203610709

MojoGrimoire.Parse.functionLiteral? 17201300883281367655

MojoGrimoire.Parse.functionList? 2164729485574174744

MojoGrimoire.Parse.misfitArms 15104159118267121827

MojoGrimoire.Parse.unchosen 16536813859015393420

MojoGrimoire.Parse.unchosenArm? 844324639830778494

MojoGrimoire.Parse.TyEnv.namesSeveral 5692448740143138653

MojoGrimoire.Parse.joinViews 15207555502651112901

MojoGrimoire.Parse.noList 11668630072446524860

MojoGrimoire.Parse.pickedText 595112086908620611
```
