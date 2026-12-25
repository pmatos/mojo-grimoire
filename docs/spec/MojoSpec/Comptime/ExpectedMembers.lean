import VersoManual
import MojoGrimoire.Comptime.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the expected type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.writtenMember? MojoGrimoire.Comptime.mayBeMember
*Definition: patterns with no type.* The pattern `.c` with no type before it is a member of
the type of the value that it is matched with. When some `enum` of the program has a
case `c`, it may be that case (`MojoGrimoire.Parse.patternMeaning`).
:::

:::readable MojoGrimoire.Comptime.numberMembers MojoGrimoire.Comptime.putMembers MojoGrimoire.Comptime.headAlone MojoGrimoire.Comptime.isCompileTime MojoGrimoire.Comptime.withMembers MojoGrimoire.Comptime.membersAsked MojoGrimoire.Comptime.membersAskedIn
*Rule: a constant as a pattern.* Where a value of the type `T` is matched and `T` has
no case `c`, the pattern `.c` stands for `T.c`, a constant that `T` declares or that the
library gives it:

```
def f(n: Int):
    match n:
        case .MAX: print("largest")  # Int.MAX
        case _: pass
```

What is wrong with `T.c` is wrong with `.c`: a member that the type
lacks is `unknownAttribute`. In an expression, `.c` has the type that is expected
there (`MojoGrimoire.Parse.TyEnv.expectedMember`).
:::

```pins

MojoGrimoire.Comptime.writtenMember? 10367052218309592353

MojoGrimoire.Comptime.mayBeMember 7406863183957291833

MojoGrimoire.Comptime.numberMembers 17948657167695733365

MojoGrimoire.Comptime.putMembers 11802541476292792022

MojoGrimoire.Comptime.headAlone 9838418109895155411

MojoGrimoire.Comptime.isCompileTime 9792713434718536972

MojoGrimoire.Comptime.withMembers 11058435261285708466

MojoGrimoire.Comptime.membersAsked 9244364792825285438

MojoGrimoire.Comptime.membersAskedIn 9898952771990064695
```
