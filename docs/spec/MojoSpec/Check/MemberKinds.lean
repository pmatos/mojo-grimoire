import VersoManual
import MojoGrimoire.Check.MemberKinds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a member of a type is" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.numberLacks MojoGrimoire.Check.stringKind? MojoGrimoire.Check.namedMembers? MojoGrimoire.Check.memberKind?
*Definition: what a member is.* The kind of a member of a type is found in the table
of the type. A constrained method of numbers is a method of the types that have it.
Only an `Int` counts its digits, and a float is no power of two and takes no
padding. A struct of the program hides the type of the library of its name, and has
the members that it declares.
:::

:::readable MojoGrimoire.Check.triviallyFlags
*Definition: flags of every type.* These say whether a copy, a move or a destruction
of a value of the type is trivial. A type has the first only when its values can be
copied.
:::

:::readable MojoGrimoire.Check.MemberKind.isMethod MojoGrimoire.Check.MemberKind.unbound?
*Rule: a method named without a call.* In `x.m`, where `x` is a value and `m` a
method of its type, no value results. The error is `unsupportedBoundMethod`,
`ambiguousCall` when `m` is overloaded, and `violatedConstraint` when only other
parameters of the type have `m`. The length of a `String` needs a unit, so
`s.__len__` is `ambiguousStringLength`. With `xs` a list and `o` an `Optional`:

```
_ = xs.append    # unsupportedBoundMethod
_ = xs.pop       # ambiguousCall
_ = o.copied     # violatedConstraint
```
:::

:::readable MojoGrimoire.Check.openTypes MojoGrimoire.Check.typeKind? MojoGrimoire.Check.typeMemberError? MojoGrimoire.Check.typeCallError?
*Rule: a member named on a type.* In `T.m`, where `T` names a type of the library,
no assignment changes a method, a constant or a type: `Int.MAX = 1` is
`immutablePlace`. A field belongs to a value and not to the type, so any use of it is
`unknownVariable`. A generic type named without its parameters gives no constant and
no type, which is `arityMismatch`. A name that `T` lacks is `unknownAttribute`, and
traits and origins have no members at all.

The call `T.m()` of a method has no value to work on, which is `arityMismatch`, or
`noMatchingInit` when the method is overloaded. A constant or a type is no function:
`Int.MAX()` is `missingMethod`.
:::

```pins
MojoGrimoire.Check.numberLacks 1178916547959041660

MojoGrimoire.Check.stringKind? 3680577814193490185

MojoGrimoire.Check.namedMembers? 16296303204408667448

MojoGrimoire.Check.memberKind? 8487645474203106151

MojoGrimoire.Check.triviallyFlags 17951994209641716699

MojoGrimoire.Check.MemberKind.isMethod 2111925309525553677

MojoGrimoire.Check.MemberKind.unbound? 4637010960158896084

MojoGrimoire.Check.openTypes 2081412082880710580

MojoGrimoire.Check.typeKind? 15252489568234830255

MojoGrimoire.Check.typeMemberError? 13082126422715021056

MojoGrimoire.Check.typeCallError? 12156521705793403776
```
