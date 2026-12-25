import VersoManual
import MojoGrimoire.Parse.AppliedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of an applied library type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.memberedGenerics MojoGrimoire.Parse.typeMemberNamed MojoGrimoire.Parse.startsMember MojoGrimoire.Parse.appliedMemberLine MojoGrimoire.Parse.atAppliedMember MojoGrimoire.Parse.memberedName
*Definition: a member of `List[Int]`.* A generic type of the library with its arguments
may stand before a member of it, which is a type, a number or a flag: `List[Int].T` is
`Int`, and `Array[Int, 3].length` is `3`. It may stand where a type is expected, as in
`var x: List[Int].T = 3`, and `List[Int].T(4)` makes a value of the type. A program
with such a member has compile-time code. The name of a type starts with a capital
letter, after any `_`, and only a type may be called here: any other call, such as
`List[Int].__init__()`, is a call of a method.
:::

:::readable MojoGrimoire.Parse.endsType MojoGrimoire.Parse.atComparison
*Definition: a type as an operand.* A type with its arguments, such as `Optional[Int]` or
`Pointer[Int, o]`, is an operand of `==` and `!=`, which compare two types, and an
argument. Before any other token it is the start of a call that makes a value of it.
:::

```pins
```
