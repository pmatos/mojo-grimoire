import VersoManual
import MojoGrimoire.Soundness.ArgumentOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping arguments typed until their loads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.PreparedAt MojoGrimoire.Soundness.typedNoIndex
Each prepared argument has its parameter’s type and records any temporary it allocates. The list element rule indexes a list. It never needs the temporary used when passing an indexed `Int` by reference.
:::

:::readable MojoGrimoire.Soundness.evalArgsWith
Evaluate arguments from left to right. When the next argument writes a permitted field, each pending operand keeps its type. The original expression, parameter and pending argument remain matched by position. All newly allocated temporaries have distinct cells beyond the original store.
:::

:::readable MojoGrimoire.Soundness.placeLocs_of_zip MojoGrimoire.Soundness.evalArgs_typed
For mutable scalar roots, the location facts at the individual positions give exactly the cells of the variables passed mutably, in argument order. The other positions can supply values, operands, read-only struct borrows and temporary structs.
:::

```pins
MojoGrimoire.Soundness.PreparedAt 16517545919047849196

MojoGrimoire.Soundness.typedNoIndex 8465162948358834093

MojoGrimoire.Soundness.evalArgsWith 10767230379921068382

MojoGrimoire.Soundness.placeLocs_of_zip 12899777560758728449

MojoGrimoire.Soundness.evalArgs_typed 2194089600460150845
```
