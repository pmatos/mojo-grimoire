import VersoManual
import MojoGrimoire.Parse.Lowering
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements before a statement" =>

:::moduleDocs
:::

An expression may need statements that run before the one that holds it.

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

```pins
MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 7275428072462822051

MojoGrimoire.Parse.BodyScope.emit 2252423798304927725

MojoGrimoire.Parse.asBlock 8552253758788383092

MojoGrimoire.Parse.hiddenName 1428133267957771077

MojoGrimoire.Parse.BodyScope.heldValue 7175709301072156641

MojoGrimoire.Parse.BodyScope.typeOf 17220836924077996622

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662
```
