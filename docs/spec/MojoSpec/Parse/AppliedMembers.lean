import VersoManual
import MojoGrimoire.Parse.AppliedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of an applied library type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.memberedGenerics MojoGrimoire.Parse.typeMemberNamed MojoGrimoire.Parse.startsMember MojoGrimoire.Parse.appliedMemberLine MojoGrimoire.Parse.comparesType MojoGrimoire.Parse.atAppliedMember MojoGrimoire.Parse.atAppliedType MojoGrimoire.Parse.memberedName MojoGrimoire.Parse.computedName?
*Definition: a member of `List[Int]`.* A generic type of the library with its arguments
may stand before a member of it, which is a type, a number or a flag: `List[Int].T` is
`Int`, and `Array[Int, 3].length` is `3`. It may stand where a type is expected, as in
`var x: List[Int].T = 3`, and `List[Int].T(4)` makes a value of the type. A program
with such a member, or with a comparison of two such types, has compile-time code. The name of a type starts with a capital
letter, after any `_`, and only a type may be called here: any other call, such as
`List[Int].__init__()`, is a call of a method.
A member that is no type by its name, such as `List[Int].pop`, is an error where a type stands
(`memberOfApplied`).
:::

:::readable MojoGrimoire.Parse.endsType
*Definition: a type as an operand.* A type with its arguments, such as `Optional[Int]` or
`Pointer[Int, o]`, is an operand of `==` and `!=`, which compare two types, and an
argument. Before any other token it is the start of a call that makes a value of it.
:::

:::readable MojoGrimoire.Parse.callsMember
*Rule: a type called through a value.* `xs.T(4)` on a list `xs` of `Int` is `Int(4)`: the member is a type, and a
call of it makes a value.
:::

```pins

MojoGrimoire.Parse.memberedGenerics 7274291395199923590

MojoGrimoire.Parse.typeMemberNamed 1136748704373720676

MojoGrimoire.Parse.startsMember 10437195379496504157

MojoGrimoire.Parse.appliedMemberLine 1318320065694143971

MojoGrimoire.Parse.comparesType 3947359846779786263

MojoGrimoire.Parse.atAppliedMember 126362545977419174

MojoGrimoire.Parse.atAppliedType 15502521795199605433

MojoGrimoire.Parse.memberedName 1872720052765347879

MojoGrimoire.Parse.endsType 324108869618938793

MojoGrimoire.Parse.computedName? 13534448258182904172
```
