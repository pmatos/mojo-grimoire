import VersoManual
import MojoGrimoire.Soundness.ListAssign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assigning a list or a popped element" =>

:::moduleDocs
:::

Assign a whole list using a scalar list literal. A scalar local may receive the result of a pop, which also changes its list receiver.

:::readable MojoGrimoire.Soundness.RunsStmt.assignRootValue MojoGrimoire.Soundness.checkedListLiteralAssign
A value of the local type is evaluated before it fills the destination, an owned variable or a `mut` parameter. A whole list literal initializes or replaces the list, which no reference name names, without changing the other local bindings.
:::

:::readable MojoGrimoire.Soundness.ListMutation.constructedRoot MojoGrimoire.Soundness.checkedListMutationAssign
Assigning a scalar pop result reads the result and overwrites the destination, which no reference name names. The list receiver changes while both bindings retain their types.
:::

```pins
MojoGrimoire.Soundness.RunsStmt.assignRootValue 2894736497845569860

MojoGrimoire.Soundness.checkedListLiteralAssign 13853636644625669575

MojoGrimoire.Soundness.ListMutation.constructedRoot 6038588957383434992

MojoGrimoire.Soundness.checkedListMutationAssign 9309901074671051331
```
