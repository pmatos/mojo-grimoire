import VersoManual
import MojoGrimoire.Soundness.ListMethodStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring and changing list locals" =>

:::moduleDocs
:::

A blank list declaration introduces a fresh uninitialized local. A pop can initialize a scalar local or appear on its own and discard its result.

:::readable MojoGrimoire.Soundness.ListMutation.signature MojoGrimoire.Soundness.ListMutation.tempOrigin MojoGrimoire.Soundness.checkedListMutationStmt MojoGrimoire.Soundness.checkedListMutationInit MojoGrimoire.Soundness.ListMutation.evalLocal
A list change calls the method of its list local with that method's signature: it has no reference origin, and of its arguments it changes and borrows only the list. So it supplies no hidden reference and keeps its result as an ordinary value. The same changed list is visible after a pop used as an initializer.
:::

:::readable MojoGrimoire.Soundness.checkedBlankListDecl MojoGrimoire.Soundness.checkedListMutationDecl MojoGrimoire.Soundness.checkedBlankListDeclStmt MojoGrimoire.Soundness.checkedPopDeclStmt MojoGrimoire.Soundness.checkedOpListMutationStmt
The statement preserves the existing bindings. A declaration, under no reference name, adds either a blank scalar list or the scalar result of a pop. An expression statement discards the result without adding a binding.
:::

```pins
MojoGrimoire.Soundness.ListMutation.signature 2639522774172036005

MojoGrimoire.Soundness.ListMutation.tempOrigin 1126601136280560199

MojoGrimoire.Soundness.checkedListMutationStmt 10200087467127507572

MojoGrimoire.Soundness.checkedListMutationInit 17374065314647848471

MojoGrimoire.Soundness.ListMutation.evalLocal 14675592446701409982

MojoGrimoire.Soundness.checkedBlankListDecl 10496091073089412683

MojoGrimoire.Soundness.checkedListMutationDecl 14789315058834490294

MojoGrimoire.Soundness.checkedBlankListDeclStmt 1342705893605561160

MojoGrimoire.Soundness.checkedPopDeclStmt 6819825151117555132

MojoGrimoire.Soundness.checkedOpListMutationStmt 16860981410427928271
```
