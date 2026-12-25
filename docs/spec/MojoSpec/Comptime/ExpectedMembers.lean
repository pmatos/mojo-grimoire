import VersoManual
import MojoGrimoire.Comptime.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the expected type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.takesType MojoGrimoire.Comptime.needsType MojoGrimoire.Comptime.needsType.text? MojoGrimoire.Comptime.mayBeMember
*Definition: members with no type.* `.c` with no type before it is a member of
the type that is expected where it stands. When some `enum` of the program has a
case `c`, it may be that case (`MojoGrimoire.Parse.expectedCase`). Braces with names,
`{x=1}`, take their type in the same way (`MojoGrimoire.Parse.bracesWithNames`).
:::

:::readable MojoGrimoire.Comptime.askedAs MojoGrimoire.Comptime.withType MojoGrimoire.Comptime.numberMembers MojoGrimoire.Comptime.putMembers MojoGrimoire.Comptime.headAlone MojoGrimoire.Comptime.isCompileTime MojoGrimoire.Comptime.toldType MojoGrimoire.Comptime.toldMembers MojoGrimoire.Comptime.openBraces MojoGrimoire.Comptime.bracesDepth MojoGrimoire.Comptime.withMembers MojoGrimoire.Comptime.membersAsked MojoGrimoire.Comptime.membersAskedIn
*Rule: a constant of the expected type.* Where the type `T` is expected and has
no case `c`, `.c` stands for `T.c`, a constant that `T` declares or that the
library gives it:

```
def f(n: Int):
    match n:
        case .MAX: print("largest")  # Int.MAX
        case _: pass
```

The type is that of the part of the subject in a pattern, that of the parameter
of the method that an operator calls (`MojoGrimoire.Parse.besideMember`), that of a declared variable, a parameter, a result, or an
element. What is wrong with `T.c` is wrong with `.c`: a member that the type
lacks is `unknownAttribute`. Where no type is expected, as for an argument of
`print`, it is `caseWithoutType`.

Braces with names become a call of the type `T` in the same way. What stands in them has
its types once `T` is known, so nested braces are read from the outside in. The parameters
of a declared type may be open: `var b: Box = {v=1}` is `Box(v=1)`.
:::

:::readable MojoGrimoire.Comptime.expectedMeaning MojoGrimoire.Comptime.constantMembers MojoGrimoire.Comptime.patternMembers
*Rule: members in constants.* The value of a constant, a default value, the
condition of a `comptime if` and a pattern of `comptime match` expect types in
the same places as the statements that run:

```
comptime ends: Tuple[Int, UInt8] = (.MIN, .MAX)
comptime top: Int = max(1, .MAX)

def f(n: Int = .MAX - 1): ...
```

A constant with no declared type expects none, so `comptime x = .MAX` is
`caseWithoutType`.
:::

```pins

MojoGrimoire.Comptime.mayBeMember 7406863183957291833

MojoGrimoire.Comptime.numberMembers 11374181692579119664

MojoGrimoire.Comptime.putMembers 5992782259472645275

MojoGrimoire.Comptime.headAlone 9838418109895155411

MojoGrimoire.Comptime.isCompileTime 9792713434718536972

MojoGrimoire.Comptime.withMembers 8343286795168863663

MojoGrimoire.Comptime.membersAsked 9244364792825285438

MojoGrimoire.Comptime.membersAskedIn 9898952771990064695

MojoGrimoire.Comptime.toldType 6023447951286623442

MojoGrimoire.Comptime.toldMembers 18286721109394102772

MojoGrimoire.Comptime.expectedMeaning 8407193046193427646

MojoGrimoire.Comptime.constantMembers 11270335821931433654

MojoGrimoire.Comptime.patternMembers 5657358815259178032

MojoGrimoire.Comptime.takesType 1881860785219332610

MojoGrimoire.Comptime.needsType 1235552729940723647

MojoGrimoire.Comptime.needsType.text? 2038994107095346430

MojoGrimoire.Comptime.askedAs 5490089596320401521

MojoGrimoire.Comptime.withType 10956537385921324045

MojoGrimoire.Comptime.openBraces 8918747565265233469

MojoGrimoire.Comptime.bracesDepth 12427102301761647551
```
