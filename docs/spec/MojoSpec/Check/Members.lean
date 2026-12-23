import VersoManual
import MojoGrimoire.Check.Members
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions and members" =>

:::moduleDocs
:::

What a name selects in a program and in a struct.

:::readable MojoGrimoire.Check.findFun MojoGrimoire.Check.turnedDecl MojoGrimoire.Check.findMethod MojoGrimoire.Check.declaresDestructor
*Definition: lookups.* A function name selects the first function of that name.
A call whose arguments have turns sees its parameters in the order of the
arguments, and its `out` result last (`turnedDecl`).
A method name selects the corresponding method of a struct. A struct declares a destructor if it
declares `__deinit__` or its older name `__del__`.
:::

:::readable MojoGrimoire.Check.fieldTy MojoGrimoire.Check.outsideElementTy
*Definition: the type of a field.* A field of a struct has its declared
type. An index past the end of a tuple or below zero is rejected, but only
once the types of the function are known. Until then such an element has
the type of all the elements when they share one. Otherwise its type is
unknown, and no operation accepts it.
:::

:::readable MojoGrimoire.Check.implicitMembers MojoGrimoire.Check.hasMember
*Definition: the members of a struct.* A struct has its fields, its
methods, and members that it does not declare: `__init__`, `__deinit__`,
`__unsafe_is_trivially_deinitable` and `__unsafe_is_trivially_movable` for every struct; `copy`
and `__unsafe_is_trivially_copyable` when its values can be copied; `__eq__` and
`__ne__` with `Equatable`, those and `__le__`, `__gt__` and `__ge__` with
`Comparable`, those two and `__hash__` with `KeyElement`; `__hash__` with
`Hashable`; `__isnot__` with `Identifiable`; `write_to` and
`write_repr_to` with `Writable`; and `write` with `Writer`. `__del__` is
never a member, even when the struct declares it as its destructor.
:::

:::readable MojoGrimoire.Check.uncopyable MojoGrimoire.Check.lackedMember MojoGrimoire.Check.memberCallError
*Rule: a member used on a struct's name.* A member $`m` that the struct
$`S` lacks is an unknown attribute of $`S`, and `copy` is `notCopyable`.
Every type of tuples has `copy`, but it requires that each element can be
copied, and is `violatedConstraint` otherwise.
A call of a field, $`S.f(e^*)`, is `unknownVariable` of $`S`, as other
uses of a field with no value of the struct are. A call of a member that
$`S` has and does not declare is an unknown attribute.
The same holds of an optional value and what it holds.
:::

:::readable MojoGrimoire.Check.repeatsFieldwise MojoGrimoire.Check.repeatedFieldwise
*Definition: a repeat of the fieldwise initializer.* An initializer of a
`@fieldwise_init` struct $`S` repeats the one that Mojo
synthesizes when it takes $`\mathsf{out}~\mathsf{self}` of type $`S`,
then one parameter per field, of the field's type, in the order of the
fields, whatever their names, and returns nothing, and each of those
parameters is `imm` or `var`, in any mix. Mojo takes any other initializer
as an overload of the synthesized one, `mut`, `var` beside `mut` and any
`ref` included. Appendix A lists the `mut` overloads whose fields are each
an $`\mathsf{Int}`, a $`\mathsf{Bool}` or `None` as a divergence. A struct
repeats it when it is `@fieldwise_init` and one of its initializers,
in declaration order, equals it.
:::

```pins
MojoGrimoire.Check.findFun 11627529209740234485

MojoGrimoire.Check.findMethod 3480572130732337297

MojoGrimoire.Check.declaresDestructor 17886954654791450062

MojoGrimoire.Check.fieldTy 13685000214102700100

MojoGrimoire.Check.outsideElementTy 2223135852916541991

MojoGrimoire.Check.implicitMembers 2982419655766321168

MojoGrimoire.Check.hasMember 16817580416946421624

MojoGrimoire.Check.uncopyable 7124154315721977570

MojoGrimoire.Check.lackedMember 3552478828413949029

MojoGrimoire.Check.memberCallError 5741964707538953742

MojoGrimoire.Check.repeatsFieldwise 17611572902339508687

MojoGrimoire.Check.repeatedFieldwise 2389014794252075317

MojoGrimoire.Check.turnedDecl 11794746015756704473
```
