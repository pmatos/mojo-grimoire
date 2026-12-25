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

:::readable MojoGrimoire.Parse.expectedCase MojoGrimoire.Parse.isUntypedMember MojoGrimoire.Parse.besideCase MojoGrimoire.Parse.memberQuestion
*Rule: a case of the expected type.* `.a` and `.a(x)` are cases of the type
that is expected where they stand: that of a declared variable, a parameter, a
result, or the left operand of an operator, whose right operand they are.
Where no type is expected the program is rejected with `caseWithoutType`, and
where the type has no such case or other member with `unknownAttribute`.
:::

:::readable MojoGrimoire.Parse.inBraces MojoGrimoire.Parse.besideValue MojoGrimoire.Parse.beforeCase
*Rule: braces beside a dictionary or a set.* A right operand `{…}` takes the type of the left
one, when that is a dictionary or a set. One that does not fit keeps a type of its own,
which the operator does not take. A left operand `{…}` takes the type of the right one in a
comparison only.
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

MojoGrimoire.Parse.expectedCase 14371670884331774073

MojoGrimoire.Parse.besideCase 15920413612448571336

MojoGrimoire.Parse.memberOfDType 11228369372762739137

MojoGrimoire.Parse.memberQuestion 13822863893756011388

MojoGrimoire.Parse.declaredValue? 5180596525482967236

MojoGrimoire.Parse.isUntypedMember 13017940404103501085

MojoGrimoire.Parse.inBraces 1928425037945774073

MojoGrimoire.Parse.besideValue 13288247394322936158

MojoGrimoire.Parse.beforeCase 1583030484149586018
```
