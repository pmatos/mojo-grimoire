import VersoManual
import MojoGrimoire.Parse.Lowering
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements before a statement" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.BodyScope.keepSecond MojoGrimoire.Parse.BodyScope.literalChain?
*Definition: the second operand of a chain.* The second operand of a chain of
comparisons becomes a value of its own, even when the first comparison is
false: a variable at its last use moves into it, and any other place is copied.
A value that an operation made, and `b^`, stay as they are. A chain in which
every comparison is one of literals is a constant, and makes no such value.
:::

:::readable MojoGrimoire.Parse.elementsOf
*Definition: the types of elements.* The elements of a literal expect the type
of the elements of the list or the array that it is to be, or each the type at
its place in a tuple.
:::

:::readable MojoGrimoire.Parse.madeByCall
*Definition: a value that is made.* An arm makes a value when it is none of a
place, a transfer, a constant and a reference.
:::

:::readable MojoGrimoire.Parse.emptyValue MojoGrimoire.Parse.appends MojoGrimoire.Parse.dryRun
*Rule: evaluating a comprehension.* `[e for x in xs if c]` is a hidden variable
and the statements that the comprehension abbreviates, which run before the
statement that holds it:

```
var h = X()
for x in xs:
    if c:
        h.append(e)
```

The clauses nest in the order of the text. `X` is the type expected of the
comprehension, if there is one: any type that makes a value without an
argument and has the method `append`. A type without the method is
`missingMethod`. An element `[]` is `invalidType`, whatever is expected.
With no type expected, `X` is `List[T]`, where `T` is the
type that `var y = e` gives `y`. The parameter of a call, an operand, an
arm of a conditional and the element of another comprehension expect no type.
:::

```pins

MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 7275428072462822051

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662

MojoGrimoire.Parse.BodyScope.emit 2252423798304927725

MojoGrimoire.Parse.asBlock 8552253758788383092

MojoGrimoire.Parse.hiddenName 1428133267957771077

MojoGrimoire.Parse.BodyScope.heldValue 7175709301072156641

MojoGrimoire.Parse.BodyScope.typeOf 17220836924077996622

MojoGrimoire.Parse.BodyScope.keepSecond 16097748303618103375

MojoGrimoire.Parse.BodyScope.literalChain? 17061122898780990675

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.emptyValue 5802110229557791313

MojoGrimoire.Parse.appends 8056997196147903162

MojoGrimoire.Parse.dryRun 4306499214311671483
```
