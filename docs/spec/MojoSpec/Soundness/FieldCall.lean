import VersoManual
import MojoGrimoire.Soundness.FieldCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Returning from a call on direct fields" =>

:::moduleDocs
:::

Consider an ordinary call with direct field arguments, including variables passed along without selecting a field. The program must be valid and its structs must have no destructors.

:::readable MojoGrimoire.Soundness.FieldBlock MojoGrimoire.Soundness.FieldBlock.run
Suppose the block runs at smaller fuel starting with its parameters bound in order. Its changes to struct cells must stay within the paths of mutable parameters. If control can reach the end, the result type must be `None`. On success, running the body with its exit cleanup gives a result of the declared type and keeps all borrows complete.
:::

:::readable MojoGrimoire.Soundness.FieldBlock.call
The same body rule applies after evaluating mixed arguments. At entry, it protects the store left by the last argument. The caller releases its temporary cells after the body exits.
:::

:::readable MojoGrimoire.Soundness.callEnd_fields MojoGrimoire.Soundness.evalCall_fields
For a valid call satisfying this block rule, the selected function determines the signature. Successful execution returns a value of the declared result type or yields `None` if the result is discarded. Direct arguments leave no temporary to release. Discarding the result preserves the store. The caller's variables keep their types and bindings, and changes to existing cells are confined to mutable arguments. A scalar operand waiting to load from a field may see a new value of the same type.
:::

```pins
MojoGrimoire.Soundness.FieldBlock 5278393860956299421

MojoGrimoire.Soundness.FieldBlock.run 13725784810196989894

MojoGrimoire.Soundness.callEnd_fields 9672815488266961255

MojoGrimoire.Soundness.evalCall_fields 6544661416490373266

MojoGrimoire.Soundness.FieldBlock.call 6321766124715695649
```
