import VersoManual
import MojoGrimoire.Soundness.ListValueElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List values and explicit destruction" =>

:::moduleDocs
:::

A list local in scope has a scalar element type. A method of that list has no reference result and its scalar result needs no early destruction.

:::readable MojoGrimoire.Soundness.ListLocalTypes MojoGrimoire.Soundness.ListLocalTypes.bind MojoGrimoire.Soundness.ListLocalTypes.scopeAfter MojoGrimoire.Soundness.listLocalTypes_params
Every list name found in the current scope has a list type with scalar elements. Parameters use other names. An ordinary declaration preserves the property if it introduces a scalar list whenever it declares a list name, and a `ref` binding preserves it if it binds no list name.
:::

:::readable MojoGrimoire.Soundness.listMethodSig_plain MojoGrimoire.Soundness.tempExpr_listMethod MojoGrimoire.Soundness.consumedSlot_var MojoGrimoire.Soundness.elabExpr_listMethod MojoGrimoire.Soundness.buildPlaces_listMethod
A call on a named list keeps its receiver and names no temporary. Its result has no reference origin and needs no destruction, so the call builds nothing in place.
:::

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral
In a program of the fragment of struct parameters, a list literal whose elements are scalar expressions of the fragment names no hidden temporary, since no element supplies a reference that needs one. With no owned slot to destroy, making its implicit operations explicit keeps it.
:::

:::readable MojoGrimoire.Soundness.elabAssign_noDrops MojoGrimoire.Soundness.tempStmt_listElementAssign MojoGrimoire.Soundness.elabStmt_listElementAssign MojoGrimoire.Soundness.elabStmt_listLiteralAssign MojoGrimoire.Soundness.elabStmt_listMethodAssign
With no destruction to schedule, an assignment whose value builds nothing in place keeps the destination and value. For an element destination this includes the scalar index. Whole-local destinations may receive a list literal or a scalar result of `pop`.
:::

```pins
MojoGrimoire.Soundness.ListLocalTypes 4883480807412000278

MojoGrimoire.Soundness.ListLocalTypes.bind 6343919548225851150

MojoGrimoire.Soundness.ListLocalTypes.scopeAfter 3503084459011084600

MojoGrimoire.Soundness.listLocalTypes_params 6276942629125504939

MojoGrimoire.Soundness.listMethodSig_plain 5224353328133185073

MojoGrimoire.Soundness.tempExpr_listMethod 7306708971675434731

MojoGrimoire.Soundness.consumedSlot_var 12561872123028050494

MojoGrimoire.Soundness.elabExpr_listMethod 18386280609788313302

MojoGrimoire.Soundness.buildPlaces_listMethod 5213645329998452468

MojoGrimoire.Soundness.tempExpr_listLiteral 2397167663578078497

MojoGrimoire.Soundness.elabExpr_listLiteral 639641807603387674

MojoGrimoire.Soundness.elabAssign_noDrops 7014396648559596421

MojoGrimoire.Soundness.tempStmt_listElementAssign 17083454745006280457

MojoGrimoire.Soundness.elabStmt_listElementAssign 17440515303606046261

MojoGrimoire.Soundness.elabStmt_listLiteralAssign 7233723167745358945

MojoGrimoire.Soundness.elabStmt_listMethodAssign 8651026628469430296
```
