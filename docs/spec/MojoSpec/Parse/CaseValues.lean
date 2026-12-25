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

:::readable MojoGrimoire.Parse.startsExpected MojoGrimoire.Parse.placeStartsExpected
*Rule: a chain that starts with a member of the expected type.* In `.a.m(x)[i].f`
the type that is expected of the whole is the one that has the member `a`. What
follows `.a` does not change that, so `var x: Int = .a.f` asks `Int` for `a`.
Parentheses around a part change nothing.
:::

:::readable MojoGrimoire.Parse.startedBy MojoGrimoire.Parse.placeStartedBy
*Definition: naming the expected type.* With a name `T` for the expected type, `.a.m(x)`
is `T.a.m(x)`. Compile-time code is evaluated in this form.
:::

:::readable MojoGrimoire.Parse.besideTy
*Rule: what an operator expects.* The right operand `.a` of an operator is a member of the
type of the parameter of the method that the left operand has for it. The left operand `.a`
is one of the type of the parameter of the reflected method of the right operand, which for
a comparison is its mirror image: `.a < x` asks for the parameter of `__gt__`. A number, a list
and another type of the library stand for their own type. There is no such type beside `and`
and `or`, where the struct has no such method or several, or on the left of a `String`
in `.a + s`, and the program is then rejected with `caseWithoutType`. The type that is expected of the
whole operation says nothing of its operands.
:::

:::readable MojoGrimoire.Parse.memberQuestion
*Definition: a member asked of a type.* A pattern `.a` that is no case of the type of
the value is a member of that type, which compile-time code finds.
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

MojoGrimoire.Parse.startsExpected 16454186005433640247

MojoGrimoire.Parse.placeStartsExpected 13075052399512466166

MojoGrimoire.Parse.startedBy 6905468664619668377

MojoGrimoire.Parse.placeStartedBy 4974667524829525275

MojoGrimoire.Parse.besideTy 137556371126624347

MojoGrimoire.Parse.memberOfDType 11228369372762739137

MojoGrimoire.Parse.memberQuestion 13822863893756011388

MojoGrimoire.Parse.declaredValue? 5180596525482967236

```
