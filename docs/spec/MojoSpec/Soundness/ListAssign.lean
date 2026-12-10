import VersoManual
import MojoGrimoire.Soundness.ListAssign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assigning a list or a popped element" =>

:::moduleDocs (fingerprint := "14067699735012283897")
:::

Assign a whole list using a scalar list literal. A scalar local may receive the result of a pop, which also changes its list receiver.

:::readable MojoGrimoire.Soundness.RunsStmt.assignRootValue MojoGrimoire.Soundness.checkedListLiteralAssign (fingerprint := "11885400522160051724")
A value of the local type is evaluated before it fills the destination, an owned variable or a `mut` parameter. A whole list literal initializes or replaces the list without changing the other local bindings.
:::

:::readable MojoGrimoire.Soundness.ListMutation.constructedRoot MojoGrimoire.Soundness.checkedListMutationAssign (fingerprint := "4225633242092331062")
Assigning a scalar pop result reads the result and overwrites the destination. The list receiver changes while both bindings retain their types.
:::
