import VersoManual
import MojoGrimoire.Comptime.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the expected type" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.spelledOut MojoGrimoire.Comptime.placeSpelledOut MojoGrimoire.Comptime.spelledCall MojoGrimoire.Comptime.startName? MojoGrimoire.Comptime.placeStartName? MojoGrimoire.Comptime.namesMethod
*Rule: all that `T.c` can be.* An expression that starts with `.c` stands for the same one with `T.c`, where `T` is
the type expected. So the arguments of `.c(…)` and of later calls may have names, and parameters
may stand in brackets. `copy`, `__init__` and the methods of operators can be called too:
```
var x: L = .make(n=3).next(by=2)
var y: L = .sized[4]()
var z: Int = .MAX.__sub__(1)
```
A method that nothing calls is `typeMismatch`, and one with parameters in brackets that the call does
not give is `arityMismatch`, as they are after `T`.
:::

:::readable MojoGrimoire.Comptime.takesType MojoGrimoire.Comptime.needsType MojoGrimoire.Comptime.needsType.text? MojoGrimoire.Comptime.mayBeMember
*Definition: patterns with no type, and braces.* The pattern `.c` with no type before it is a member of
the type of the value that it is matched with. When some `enum` of the program has a
case `c`, it may be that case (`MojoGrimoire.Parse.patternMeaning`). Braces with names,
`{x=1}`, take the type that is expected where they stand (`MojoGrimoire.Parse.bracesWithNames`).
:::

:::readable MojoGrimoire.Comptime.askedAs MojoGrimoire.Comptime.withType MojoGrimoire.Comptime.numberMembers MojoGrimoire.Comptime.putMembers MojoGrimoire.Comptime.headAlone MojoGrimoire.Comptime.isCompileTime MojoGrimoire.Comptime.toldType MojoGrimoire.Comptime.toldMembers MojoGrimoire.Comptime.openBraces MojoGrimoire.Comptime.nests MojoGrimoire.Comptime.bracesDepth MojoGrimoire.Comptime.withMembers MojoGrimoire.Comptime.membersAsked MojoGrimoire.Comptime.membersAskedIn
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

Braces with names become a call of the type `T` in the same way. What stands in them has
its types once `T` is known, so nested braces are read from the outside in. The parameters
of a declared type may be open: `var b: Box = {v=1}` is `Box(v=1)`. Braces under a `^` take no
type: `{v=1}^` is `transferFromElement`. A reference cannot name a member of
its type, since the value lies nowhere in memory: `ref x: T = .c` is `escapingReference`.
:::

:::readable MojoGrimoire.Comptime.constantMembers MojoGrimoire.Comptime.patternMembers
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

MojoGrimoire.Comptime.numberMembers 1364708244413041524

MojoGrimoire.Comptime.putMembers 5992782259472645275

MojoGrimoire.Comptime.headAlone 9838418109895155411

MojoGrimoire.Comptime.isCompileTime 9792713434718536972

MojoGrimoire.Comptime.withMembers 157169213836810301

MojoGrimoire.Comptime.membersAsked 9244364792825285438

MojoGrimoire.Comptime.membersAskedIn 9898952771990064695

MojoGrimoire.Comptime.toldType 6023447951286623442

MojoGrimoire.Comptime.toldMembers 18286721109394102772

MojoGrimoire.Comptime.constantMembers 9024488213251360052

MojoGrimoire.Comptime.patternMembers 5657358815259178032

MojoGrimoire.Comptime.takesType 17129271478563480165

MojoGrimoire.Comptime.needsType 13205182299311994185

MojoGrimoire.Comptime.needsType.text? 2038994107095346430

MojoGrimoire.Comptime.askedAs 3985854569553020455

MojoGrimoire.Comptime.withType 5687901811774964812

MojoGrimoire.Comptime.openBraces 14935156416653793524

MojoGrimoire.Comptime.bracesDepth 12427102301761647551

MojoGrimoire.Comptime.spelledOut 9337182360292397614

MojoGrimoire.Comptime.placeSpelledOut 5553738473218405433

MojoGrimoire.Comptime.spelledCall 3807421588074437309

MojoGrimoire.Comptime.startName? 9070383711247234616

MojoGrimoire.Comptime.placeStartName? 12558660558231820352

MojoGrimoire.Comptime.namesMethod 1787932888393631039

MojoGrimoire.Comptime.nests 1784731267811495351
```
