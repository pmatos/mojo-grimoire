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

:::readable MojoGrimoire.Parse.BodyScope.assignTo
*Rule: an assignment inside an expression.* `x := e` does what the statement
`x = e` does, and its value is then $`x`. So a type kept in memory is not
copied, and a later operand that changes $`x` changes the value too. For a type
passed by value, such as `Int`, the value is the one that was assigned. $`x`
must exist, for `:=` declares nothing, and it may be uninitialized before.
:::

:::readable MojoGrimoire.Parse.valueConditional? MojoGrimoire.Parse.BodyScope.typeInPlace? MojoGrimoire.Parse.storesDirectly
*Definition: storage for a conditional.* The value of a conditional can be
made where the statement puts it when it has a type other than `None`, which
is the one expected if there is one, and when an assignment stores into the
place directly: a variable, what a returned reference points to, or a field or
an element of one that no setter writes and whose index runs no call.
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
```
