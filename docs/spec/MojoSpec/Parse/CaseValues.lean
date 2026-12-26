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

:::readable MojoGrimoire.Parse.isUntypedMember MojoGrimoire.Parse.lacksType MojoGrimoire.Parse.takesExpected
*Definition: what takes its type from its place.* An expression that starts with `.a` or
`.a(x)`, and braces with names, `{x=1}`, have the type that is expected where they stand. Other braces, `{1, 2}` or `{1: 2}`, take
that type too, and are a set or a dictionary only where none is expected.
:::

:::readable MojoGrimoire.Parse.memberQuestion MojoGrimoire.Parse.askedOfStart
*Definition: a member asked of a type.* A pattern `.a` that is no case of the type of
the value is a member of that type, which compile-time code finds. It finds the type of
braces with names, and of what starts with `.a`, in the same way.
:::

:::readable MojoGrimoire.Parse.inBraces MojoGrimoire.Parse.besideBraces
*Rule: braces beside a dictionary, a set, a tuple or a vector.* The type expected of an operand `{…}` is that of the
other operand, when this is a dictionary, a set, a tuple or a vector: `v + {1, 2}` adds a vector
that `{1, 2}` makes. Beside a tuple or a vector the braces hold values, not pairs.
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
MojoGrimoire.Parse.takesExpected 13598796028310462364

MojoGrimoire.Parse.casesOf? 7021417753564075047

MojoGrimoire.Parse.caseOfEnum 6294685713929921134

MojoGrimoire.Parse.startsExpected 4724111777266636425
MojoGrimoire.Parse.placeStartsExpected 13075052399512466166
MojoGrimoire.Parse.startedBy 16307426668128961316
MojoGrimoire.Parse.placeStartedBy 4974667524829525275
MojoGrimoire.Parse.besideBraces 7408755647402455976

MojoGrimoire.Parse.memberOfDType 11228369372762739137

MojoGrimoire.Parse.memberQuestion 13822863893756011388

MojoGrimoire.Parse.declaredValue? 5180596525482967236

MojoGrimoire.Parse.isUntypedMember 14306560890107319658
MojoGrimoire.Parse.lacksType 16363083333948265701
MojoGrimoire.Parse.inBraces 1928425037945774073
MojoGrimoire.Parse.calledCase 5073304323404273312

MojoGrimoire.Parse.askedOfStart 11605363909187043264
```
