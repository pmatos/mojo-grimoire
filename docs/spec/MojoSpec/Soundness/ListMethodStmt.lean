import VersoManual
import MojoGrimoire.Soundness.ListMethodStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring and changing list locals" =>

:::moduleDocs (fingerprint := "8984522236388086548")
:::

A blank list declaration introduces a fresh uninitialized local. A pop can initialize a scalar local or appear on its own and discard its result.

:::readable MojoGrimoire.Soundness.ListMutation.tempOrigin MojoGrimoire.Soundness.checkedListMutationStmt MojoGrimoire.Soundness.checkedListMutationInit MojoGrimoire.Soundness.ListMutation.evalLocal (fingerprint := "4526307237890279517")
A list method supplies no hidden reference and keeps its result as an ordinary value. The same changed list is visible after a pop used as an initializer.
:::

:::readable MojoGrimoire.Soundness.checkedBlankListDecl MojoGrimoire.Soundness.checkedListMutationDecl MojoGrimoire.Soundness.checkedBlankListDeclStmt MojoGrimoire.Soundness.checkedPopDeclStmt MojoGrimoire.Soundness.checkedOpListMutationStmt (fingerprint := "2608635048196942990")
The statement preserves the existing bindings. A declaration adds either a blank scalar list or the scalar result of a pop. An expression statement discards the result without adding a binding.
:::
