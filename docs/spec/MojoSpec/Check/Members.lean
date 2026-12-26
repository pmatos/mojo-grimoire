import VersoManual
import MojoGrimoire.Check.Members
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions and members" =>

:::moduleDocs
:::

What a name selects in a program and in a struct.

:::readable MojoGrimoire.Check.findFun MojoGrimoire.Check.turnedDecl MojoGrimoire.Check.findMethod MojoGrimoire.Check.declaresDestructor MojoGrimoire.Check.raisesAtTop
*Definition: lookups.* A function name selects the first function of that name.
A call whose arguments have turns sees its parameters in the order of the
arguments, and its `out` result last (`turnedDecl`).
A method name selects the corresponding method of a struct. A struct declares a destructor if it
declares `__deinit__` or its older name `__del__`. A call raises at the top
of an expression when the function, method, initializer or function type that
it names is declared to raise (`raisesAtTop`).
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
The same holds of an optional value and what it holds, and of an iterator that owns its elements. An `OwnedPointer` has no
`copy`, whatever it owns. An `Atomic`, whatever it holds, and a hasher cannot be copied.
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
in declaration order, equals it. The initializer that the cases of an `enum` or
a `union` use is not one that a program can repeat.
:::

:::readable MojoGrimoire.Check.operatorNoMatch MojoGrimoire.Check.failedOperator
*Failure to select an overload.* If no overload fits a comparison
operator, the method name is preserved and the diagnostic is
`noMatchingMethod`. A static call through the struct name reports a
function mismatch instead.
:::

```pins
MojoGrimoire.Check.findFun 2617531712778524561

MojoGrimoire.Check.findMethod 8128808853612838083

MojoGrimoire.Check.declaresDestructor 14588162471256059080

MojoGrimoire.Check.raisesAtTop 13973036091178032678

MojoGrimoire.Check.fieldTy 3342129472323226436

MojoGrimoire.Check.outsideElementTy 6068131152181372763

MojoGrimoire.Check.implicitMembers 11426641313847022288

MojoGrimoire.Check.hasMember 3274137854846114089

MojoGrimoire.Check.uncopyable 17277507394844049307

MojoGrimoire.Check.lackedMember 17031351869270479104

MojoGrimoire.Check.memberCallError 3552758324668195594

MojoGrimoire.Check.repeatsFieldwise 6509758633838644828

MojoGrimoire.Check.repeatedFieldwise 11655077693779067147

MojoGrimoire.Check.turnedDecl 16402837330960697362

MojoGrimoire.Check.operatorNoMatch 10172505016072624333

MojoGrimoire.Check.failedOperator 1040901672830759040
```
