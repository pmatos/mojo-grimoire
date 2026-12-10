import VersoManual
import MojoGrimoire.Soundness.ListValueElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List values and explicit destruction" =>

:::moduleDocs (fingerprint := "3566941321343227632")
:::

A list local in scope has a scalar element type. A method of that list has no reference result and its scalar result needs no early destruction.

:::readable MojoGrimoire.Soundness.ListLocalTypes MojoGrimoire.Soundness.ListLocalTypes.bind MojoGrimoire.Soundness.ListLocalTypes.scopeAfter MojoGrimoire.Soundness.listLocalTypes_params (fingerprint := "9656343739092589332")
Every list name found in the current scope has a list type with scalar elements. Parameters use other names. An ordinary declaration preserves the property if it introduces a scalar list whenever it declares a list name, and a `ref` binding preserves it if it binds no list name.
:::

:::readable MojoGrimoire.Soundness.listMethodSig_plain MojoGrimoire.Soundness.tempExpr_listMethod MojoGrimoire.Soundness.consumedSlot_var MojoGrimoire.Soundness.elabExpr_listMethod MojoGrimoire.Soundness.buildPlaces_listMethod (fingerprint := "7238436831355780770")
A call on a named list keeps its receiver and names no temporary. Its result has no reference origin and needs no destruction, so the call builds nothing in place.
:::

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral (fingerprint := "8103555120139191972")
In a program of the fragment of struct parameters, a list literal whose elements are scalar expressions of the fragment names no hidden temporary, since no element supplies a reference that needs one. With no owned slot to destroy, making its implicit operations explicit keeps it.
:::

:::readable MojoGrimoire.Soundness.elabAssign_noDrops MojoGrimoire.Soundness.tempStmt_listElementAssign MojoGrimoire.Soundness.elabStmt_listElementAssign MojoGrimoire.Soundness.elabStmt_listLiteralAssign MojoGrimoire.Soundness.elabStmt_listMethodAssign (fingerprint := "18167982011423411949")
With no destruction to schedule, an assignment whose value builds nothing in place keeps the destination and value. For an element destination this includes the scalar index. Whole-local destinations may receive a list literal or a scalar result of `pop`.
:::
