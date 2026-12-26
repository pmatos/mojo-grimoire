import VersoManual
import MojoGrimoire.Check.MemberNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members of the types of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.MemberKind MojoGrimoire.Check.Members MojoGrimoire.Check.Members.kind?
*Definition: the kinds of members.* A member of a type of the library is one of
six things. A *field* is a part of each value. A *constant* and a *type* are given
by the type alone, whatever the value. A *method* is declared once, an *overloaded*
method several times, and a *constrained* method exists only for some parameters of
the type. For example, of an `Int`, `MAX` is a constant, `device_type` is a type,
`clamp` is a method and `__round__` is overloaded, and of a `Slice`, `start` is a
field.
:::

:::readable MojoGrimoire.Check.numberMembers MojoGrimoire.Check.boolMembers MojoGrimoire.Check.dtypeMembers
*Table: the members of numbers, of `Bool` and of `DType`.* Every number type has the
same members, whatever its width.
:::

:::readable MojoGrimoire.Check.listMembers MojoGrimoire.Check.arrayMembers MojoGrimoire.Check.viewMembers MojoGrimoire.Check.optionalMembers MojoGrimoire.Check.tupleMembers
*Table: the members of collections.* These are those of `List`, `Array`, `Span`,
`Optional` and `Tuple`. An array has the method `unsafe_assume_init` only when its elements are
uninitialized.
:::

:::readable MojoGrimoire.Check.errorMembers MojoGrimoire.Check.codepointMembers MojoGrimoire.Check.stopIterationMembers MojoGrimoire.Check.sliceMembers MojoGrimoire.Check.fileMembers
*Table: the members of the other types.* These are those of `Error`, `Codepoint`,
`StopIteration`, `Slice` and `FileHandle`.
:::

```pins
MojoGrimoire.Check.MemberKind 12285774549034104214

MojoGrimoire.Check.Members 15101514866048162480

MojoGrimoire.Check.Members.kind? 11796089127497434028

MojoGrimoire.Check.numberMembers 14888443092429758779

MojoGrimoire.Check.boolMembers 4015881050488000234

MojoGrimoire.Check.dtypeMembers 14256399043281187377

MojoGrimoire.Check.listMembers 7248347066074069979

MojoGrimoire.Check.arrayMembers 8296164176569468871

MojoGrimoire.Check.optionalMembers 17160987598544589046

MojoGrimoire.Check.tupleMembers 8667954145508397116

MojoGrimoire.Check.errorMembers 737778774986195554

MojoGrimoire.Check.codepointMembers 7277526963239150651

MojoGrimoire.Check.stopIterationMembers 16490047089821028971

MojoGrimoire.Check.sliceMembers 7055266944177773015

MojoGrimoire.Check.fileMembers 7653497803887929339

MojoGrimoire.Check.viewMembers 5125034575208477757
```
