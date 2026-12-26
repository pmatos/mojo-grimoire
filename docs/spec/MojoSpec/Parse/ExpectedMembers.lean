import VersoManual
import MojoGrimoire.Parse.ExpectedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A member of the expected type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.memberOfType MojoGrimoire.Parse.TyEnv.expectedMember
*Rule: a member of the expected type.* `.a` and `.a(x)` are `T.a` and `T.a(x)`, where `T` is the
type that is expected where they stand: that of a declared variable, a parameter, a field, a result or an
element of such a type. Any member can stand there: a case of an `enum`, a constant, a
static method, a method with its receiver as the first argument, `__init__`, or a bound
of a number.
```
var x: L = .a
var y: Int8 = .MAX
x = .next(.b)
```
The error is the one that `T.a` has: `unknownAttribute` for a name that the type lacks,
`unknownVariable` for a field, and `missingMethod` for the call of a constant. An
`Optional[L]` has members of its own, and not those of `L`. Where no type is expected the program is
rejected with `caseWithoutType`.
:::

:::readable MojoGrimoire.Parse.openCall?
*Rule: a member as the only argument of a generic call.* `min(.a, .b)`, `Optional(.a)` and `List(.a)` take
a value of any type, so nothing tells which type has the member. No declaration fits: `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.askedStart
*Definition: the type expected of a member.* Where compile-time code needs the type that is expected
of an expression that starts with `.c`, the answer is that of its place in the statement.
:::

:::readable MojoGrimoire.Parse.constantOfStruct MojoGrimoire.Parse.madeValue MojoGrimoire.Parse.madeValues
*Rule: a constant of the expected type.* A constant is a value that was made at compile time.
`.a` puts that value where it stands, and runs no initializer of the program.
:::

```pins

MojoGrimoire.Parse.TyEnv.memberOfType 286195370626459277

MojoGrimoire.Parse.TyEnv.expectedMember 15349549218847493449

MojoGrimoire.Parse.constantOfStruct 4003274468749085126

MojoGrimoire.Parse.madeValue 552399341521523381

MojoGrimoire.Parse.madeValues 2607097434080529607

MojoGrimoire.Parse.openCall? 8701587511231361074

MojoGrimoire.Parse.askedStart 3685866891351637935
```
