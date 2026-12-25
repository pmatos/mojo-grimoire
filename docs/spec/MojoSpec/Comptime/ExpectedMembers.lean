import VersoManual
import MojoGrimoire.Comptime.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the expected type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.writtenMember? MojoGrimoire.Comptime.mayBeMember
*Definition: members with no type.* `.c` with no type before it is a member of
the type that is expected where it stands. When some `enum` of the program has a
case `c`, it may be that case (`MojoGrimoire.Parse.expectedCase`).
:::

:::readable MojoGrimoire.Comptime.numberMembers MojoGrimoire.Comptime.putMembers MojoGrimoire.Comptime.headAlone MojoGrimoire.Comptime.isCompileTime MojoGrimoire.Comptime.withMembers MojoGrimoire.Comptime.membersAsked MojoGrimoire.Comptime.membersAskedIn
*Rule: a constant of the expected type.* Where the type `T` is expected and has
no case `c`, `.c` stands for `T.c`, a constant that `T` declares or that the
library gives it:

```
def f(n: Int):
    match n:
        case .MAX: print("largest")  # Int.MAX
        case _: pass
```

The type is that of the part of the subject in a pattern, that of the other side
of an operator, that of a declared variable, a parameter, a result, or an
element. What is wrong with `T.c` is wrong with `.c`: a member that the type
lacks is `unknownAttribute`. Where no type is expected, as for an argument of
`print`, it is `caseWithoutType`.
:::

```pins

MojoGrimoire.Comptime.writtenMember? 10693640555619602893

MojoGrimoire.Comptime.mayBeMember 7406863183957291833

MojoGrimoire.Comptime.numberMembers 17948657167695733365

MojoGrimoire.Comptime.putMembers 6489957311652373747

MojoGrimoire.Comptime.headAlone 9838418109895155411

MojoGrimoire.Comptime.isCompileTime 9792713434718536972

MojoGrimoire.Comptime.withMembers 11058435261285708466

MojoGrimoire.Comptime.membersAsked 9244364792825285438

MojoGrimoire.Comptime.membersAskedIn 9898952771990064695
```
