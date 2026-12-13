import VersoManual
import MojoGrimoire.Soundness.ListMethodStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring and changing list locals" =>

:::moduleDocs
:::

A blank list declaration introduces a fresh uninitialized local. A pop can initialize a scalar local or appear on its own and discard its result.

:::readable MojoGrimoire.Soundness.ListMutation.signature MojoGrimoire.Soundness.ListMutation.noConsumed MojoGrimoire.Soundness.ListMutation.tempOrigin MojoGrimoire.Soundness.checkedListMutationStmt MojoGrimoire.Soundness.checkedListMutationInit MojoGrimoire.Soundness.ListMutation.evalLocal
A list change calls the method of its list local with that method's signature: it has no reference origin, and of its arguments it changes and borrows only the list. So it supplies no hidden reference and keeps its result as an ordinary value. It takes none of its arguments by transfer, since an appended value is a scalar expression and an index is only read. The same changed list is visible after a pop used as an initializer, whether the pop is read by value or by reference.
The statement result follows when either mode of validating the
method preserves the frame and supplies the same list mutation.
:::

:::readable MojoGrimoire.Soundness.deadCallMethodReads
Inspecting a method call for a consumed result origin preserves the
state on success.
:::

:::readable MojoGrimoire.Soundness.checkedBlankListDecl MojoGrimoire.Soundness.checkedListMutationDecl MojoGrimoire.Soundness.checkedBlankListDeclStmt MojoGrimoire.Soundness.checkedPopDeclStmt MojoGrimoire.Soundness.checkedOpListMutationStmt
The statement preserves the existing bindings. A declaration of a name other than `_`, under no reference name, adds either a blank scalar list or the scalar result of a pop. An expression statement discards the result without adding a binding.
:::

```pins
MojoGrimoire.Soundness.deadCallMethodReads 12428861042874828755

MojoGrimoire.Soundness.ListMutation.signature 2639522774172036005

MojoGrimoire.Soundness.ListMutation.noConsumed 11076244670541970539

MojoGrimoire.Soundness.ListMutation.tempOrigin 1126601136280560199

MojoGrimoire.Soundness.checkedListMutationStmt 1332697276547411307

MojoGrimoire.Soundness.checkedListMutationInit 15881285979342288665

MojoGrimoire.Soundness.ListMutation.evalLocal 14457043368074587875

MojoGrimoire.Soundness.checkedBlankListDecl 12417048928318311200

MojoGrimoire.Soundness.checkedListMutationDecl 14508524444197670966

MojoGrimoire.Soundness.checkedBlankListDeclStmt 11345657587757938235

MojoGrimoire.Soundness.checkedPopDeclStmt 12360438512094811498

MojoGrimoire.Soundness.checkedOpListMutationStmt 16860981410427928271
```
