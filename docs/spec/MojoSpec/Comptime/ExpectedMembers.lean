import VersoManual
import MojoGrimoire.Comptime.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of the expected type" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.spelledOut MojoGrimoire.Comptime.placeSpelledOut MojoGrimoire.Comptime.spelledCall MojoGrimoire.Comptime.namesMethod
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
its types once `T` is known, and `{1, 2}` for a type known by its traits alone is read as an argument of
that type (`openBraces`). So nested braces are read from the outside in. The parameters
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

:::readable MojoGrimoire.Comptime.isBraces MojoGrimoire.Comptime.unasked MojoGrimoire.Comptime.wholeUnbraced MojoGrimoire.Comptime.elementsUnbraced MojoGrimoire.Comptime.armsUnbraced MojoGrimoire.Comptime.withTypeInside
*Rule: braces inside an expression.* `{…}` as an argument stands for a value of the parameter's type. The
values in it are computed at the place of the braces in the text, and the value of the struct is made from them
when the call takes its arguments, as a conversion is. The braces of `raise {…}` are the whole value, as those that a
variable starts with are, and so are the braces that are an arm of `a if c else b`.
So are the braces that are an element of a list or a tuple that is a whole value: they are made
one after the other, and `var xs: List[P] = [{1, 2, 3}]` is `noMatchingInit` when no initializer
of `P` takes three values.
:::

:::readable MojoGrimoire.Comptime.madeByType MojoGrimoire.Comptime.tellsNew
*Rule: braces without names.* `{1, 2}` is `S(1, 2)` where a struct `S` of the program or a complex number is
expected, and
`{1}` is an `Optional` where one is. Everywhere else it is a set, and a dictionary with keys.
:::

```pins
MojoGrimoire.Comptime.mayBeMember 7406863183957291833

MojoGrimoire.Comptime.numberMembers 14582125115393259720

MojoGrimoire.Comptime.putMembers 7525900774275998916

MojoGrimoire.Comptime.headAlone 9838418109895155411

MojoGrimoire.Comptime.isCompileTime 9792713434718536972

MojoGrimoire.Comptime.withMembers 14612999535429297904

MojoGrimoire.Comptime.membersAsked 9244364792825285438

MojoGrimoire.Comptime.membersAskedIn 9898952771990064695

MojoGrimoire.Comptime.toldType 6023447951286623442

MojoGrimoire.Comptime.toldMembers 16896531138695390460

MojoGrimoire.Comptime.constantMembers 2214731160643170461

MojoGrimoire.Comptime.patternMembers 5657358815259178032

MojoGrimoire.Comptime.takesType 3296944992835314827

MojoGrimoire.Comptime.needsType 4103952864991639444

MojoGrimoire.Comptime.needsType.text? 2038994107095346430

MojoGrimoire.Comptime.askedAs 11986424840457652760

MojoGrimoire.Comptime.withType 5687901811774964812

MojoGrimoire.Comptime.openBraces 14810405891901415258

MojoGrimoire.Comptime.bracesDepth 12427102301761647551

MojoGrimoire.Comptime.isBraces 10181610174859355404

MojoGrimoire.Comptime.unasked 18284620870353819692

MojoGrimoire.Comptime.wholeUnbraced 12724354413282321041

MojoGrimoire.Comptime.withTypeInside 9584132770127027193

MojoGrimoire.Comptime.madeByType 5162853946379616408

MojoGrimoire.Comptime.tellsNew 14853379450576742216

MojoGrimoire.Comptime.spelledOut 9337182360292397614

MojoGrimoire.Comptime.placeSpelledOut 5553738473218405433

MojoGrimoire.Comptime.spelledCall 3807421588074437309

MojoGrimoire.Comptime.namesMethod 1787932888393631039

MojoGrimoire.Comptime.nests 9206741328568696850

MojoGrimoire.Comptime.armsUnbraced 7732871640344806136

MojoGrimoire.Comptime.elementsUnbraced 4308399025890019906
```
