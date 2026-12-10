import VersoManual
import MojoGrimoire.Soundness.ListMethodStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring and changing list locals" =>

:::moduleDocs (fingerprint := "1405349618023873038")
:::

A blank list declaration introduces a fresh uninitialized local. A pop can initialize a scalar local or appear on its own and discard its result.

:::readable MojoGrimoire.Soundness.ListMutation.signature MojoGrimoire.Soundness.ListMutation.tempOrigin MojoGrimoire.Soundness.checkedListMutationStmt MojoGrimoire.Soundness.checkedListMutationInit MojoGrimoire.Soundness.ListMutation.evalLocal (fingerprint := "12112226673770345807")
A list change calls the method of its list local with that method's signature: it has no reference origin, and of its arguments it changes and borrows only the list. So it supplies no hidden reference and keeps its result as an ordinary value. The same changed list is visible after a pop used as an initializer.
:::

:::readable MojoGrimoire.Soundness.checkedBlankListDecl MojoGrimoire.Soundness.checkedListMutationDecl MojoGrimoire.Soundness.checkedBlankListDeclStmt MojoGrimoire.Soundness.checkedPopDeclStmt MojoGrimoire.Soundness.checkedOpListMutationStmt (fingerprint := "8038621513046149242")
The statement preserves the existing bindings. A declaration, under no reference name, adds either a blank scalar list or the scalar result of a pop. An expression statement discards the result without adding a binding.
:::
