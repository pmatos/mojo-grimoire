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

:::readable MojoGrimoire.Parse.expectedCase MojoGrimoire.Parse.isUntypedMember MojoGrimoire.Parse.besideCase MojoGrimoire.Parse.memberQuestion
*Rule: a case of the expected type.* `.a` and `.a(x)` are cases of the type
that is expected where they stand: that of a declared variable, a parameter, a
result, or the left operand of an operator, whose right operand they are.
Where no type is expected the program is rejected with `caseWithoutType`, and
where the type has no such case or other member with `unknownAttribute`.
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

MojoGrimoire.Parse.besideCase 9269502561253074534

MojoGrimoire.Parse.memberOfDType 11228369372762739137

MojoGrimoire.Parse.memberQuestion 13822863893756011388

MojoGrimoire.Parse.declaredValue? 5180596525482967236

MojoGrimoire.Parse.calledCase 5073304323404273312

MojoGrimoire.Parse.isUntypedMember 13017940404103501085
```
