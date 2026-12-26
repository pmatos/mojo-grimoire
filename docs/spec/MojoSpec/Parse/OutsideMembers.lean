import VersoManual
import MojoGrimoire.Parse.OutsideMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members not specified yet" =>

:::moduleDocs
:::

Some members of the library's types are outside the subset. A use of one is
no error: a name that the type lacks is.

:::readable MojoGrimoire.Parse.unmodelledListMembers
*Definition: unavailable list members.* The members of `List` whose
types are not specified yet are those listed: the method that gives the
list's allocation, and private members that use its type.
The length field, growth, annotations, the pointers to the storage and its teardown are defined.
A name that `List` lacks is no such member, and stays an unknown
attribute.
:::

:::readable MojoGrimoire.Parse.unmodelledViewMembers
*Definition: unavailable members of views.* These members of a `Span` are not specified yet: `apply`
and `count`, which take functions of vectors, `as_ref` with arguments, changes of the origin, names of types, niches,
and the private members other than `_len` and `_data`.
:::

:::readable MojoGrimoire.Parse.compileTimeMember
*Definition: compile-time members.* These are the members that the type alone
gives: the constants and the types among the members of a type of the library
(`MojoGrimoire.Check.memberKind?`), and the three flags
`__unsafe_is_trivially_movable`, `__unsafe_is_trivially_copyable` and
`__unsafe_is_trivially_deinitable`. A range also has the types `Element`,
`IteratorType`, `ReversedType` and `dtype`, and a strided range
`forward`. A struct has the flags for a move and a destruction, and that for a
copy when it supports copying. A field or method that
the struct declares keeps its own meaning, even one whose name
matches a compile-time member. Where the value of such a member is not
defined here (`TyEnv.typeConstant`), its use is outside the subset.
:::

:::readable MojoGrimoire.Parse.unmodelledNumberMembers MojoGrimoire.Parse.outsideNumberMember
*Definition: unavailable members of numbers.* The methods of a number that
are not specified yet are those listed: the operators called by name, such as
`x.__add__(y)`, the conversions and roundings called by name, and the
operations on the lanes of a vector. The operators themselves are specified.
:::

:::readable MojoGrimoire.Parse.numberCallOutside MojoGrimoire.Parse.vectorMemberOutside
*Definition: vectors.* A call of a number type with several values, such as
`Int8(1, 2)`, is outside the subset. So are a member of a vector that the
sections on vectors do not describe, and an operation whose
result nothing fixes. So is a member written with a dot alone, `.uint32`, in a
running program that has no `DType`.
:::

:::readable MojoGrimoire.Parse.viewCallOutside
*Excluded calls with views.* `+`, `+=` and `*` on a list of views are outside the subset, and so is a call of a
generic function whose result has the type of a parameter that takes a view.
:::

```pins
MojoGrimoire.Parse.unmodelledListMembers 12843756024742955082

MojoGrimoire.Parse.compileTimeMember 6303120237236641317

MojoGrimoire.Parse.unmodelledNumberMembers 9089556892213023573

MojoGrimoire.Parse.outsideNumberMember 13902433124534579941

MojoGrimoire.Parse.numberCallOutside 12269250948869971670

MojoGrimoire.Parse.vectorMemberOutside 13839327658246671811

MojoGrimoire.Parse.viewCallOutside 3487639937285389406

MojoGrimoire.Parse.unmodelledViewMembers 17043829443440541315
```
