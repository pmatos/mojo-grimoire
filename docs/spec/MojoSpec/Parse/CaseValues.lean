import VersoManual
import MojoGrimoire.Parse.CaseValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Naming a case" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.casesOf? MojoGrimoire.Parse.caseOfEnum
*Rule: a case of an `enum`.* `E.a` is the value of the case `a`. A variable
`e` of the type `E` has the cases as members too, so `e.a` is the same value
whatever `e` holds.
:::

:::readable MojoGrimoire.Parse.calledCase
*Rule: a call of a case.* `E.a` is a value already, so `E.a(x)`, `e.a(x)` and
`.a(x)` call its `__call__`. A type that declares none gives a `missingMethod`.
:::

:::readable MojoGrimoire.Parse.expectedCase MojoGrimoire.Parse.isUntypedMember MojoGrimoire.Parse.memberQuestion
*Rule: a case of the expected type.* `.a` and `.a(x)` are cases of the type
that is expected where they stand: that of a declared variable, a parameter, a
result, or the parameter of the method that an operator beside them calls.
Where no type is expected the program is rejected with `caseWithoutType`, and
where the type has no such case or other member with `unknownAttribute`.
Braces with names, `{x=1}`, get their type from the same places.
:::

:::readable MojoGrimoire.Parse.inBraces MojoGrimoire.Parse.besideBraces
*Rule: braces beside a dictionary, a set or a vector.* The type expected of an operand `{…}` is that of the
other operand, when this is a dictionary, a set or a vector: `v + {1, 2}` adds a vector
that `{1, 2}` makes. Beside a vector the braces hold values, not pairs.
:::

:::readable MojoGrimoire.Parse.memberOfDType
*Rule: a member of `DType` where one is expected.* `.int8` is `DType.int8` as the
value of a variable, an argument, a result or an operand of `==` that has the
type `DType`.
:::

:::readable MojoGrimoire.Parse.declaredValue?
*Rule: a declaration in the place of a value.* `var a` and `ref a` are targets.
Where a value is expected, as in `x = var a`, the name has no type: `invalidType`.
:::

```pins

MojoGrimoire.Parse.casesOf? 7021417753564075047

MojoGrimoire.Parse.caseOfEnum 6294685713929921134

MojoGrimoire.Parse.expectedCase 12882263440120525305
MojoGrimoire.Parse.besideBraces 11923196937899854764

MojoGrimoire.Parse.memberOfDType 11228369372762739137

MojoGrimoire.Parse.memberQuestion 13822863893756011388

MojoGrimoire.Parse.declaredValue? 5180596525482967236

MojoGrimoire.Parse.isUntypedMember 827884721347070273
MojoGrimoire.Parse.inBraces 1928425037945774073
MojoGrimoire.Parse.calledCase 5073304323404273312
```
