import VersoManual
import MojoGrimoire.Core.Dict
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of dictionaries" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.isDictTy MojoGrimoire.Core.entriesField MojoGrimoire.Core.tableField MojoGrimoire.Core.entryValue
*Definition: a type of dictionaries.* `Dict[K, V]` is a type like that of a
struct, named by its text as a type of tuples is. A dictionary holds two
lists that no program can name: its pairs, in the order of the slots of its
hash table, and the table. A reference that a method of the dictionary
returns points into one of the pairs.
:::

:::readable MojoGrimoire.Core.dictCall MojoGrimoire.Core.literalMethod
*Definition: a dictionary literal.* Before its type is known, a literal
$`\{k_1 : v_1, \ldots, k_n : v_n\}` is a call whose arguments are all the keys and
then all the values. So the keys are evaluated first, left to right, and
then the values.
:::

:::readable MojoGrimoire.Core.copyingLookups MojoGrimoire.Core.constrainedLookup MojoGrimoire.Core.constrainedMethod
*Rule: methods that need copies.* `find`, `update`, `|`, `|=`, `==` and `!=`
copy or compare the pairs of a dictionary. One whose keys or values cannot
be copied does not have them, and calling one is a `violatedConstraint`, as is
a comparison of tuples, or of shared owners, whose values lack it.
:::

```pins

MojoGrimoire.Core.isDictTy 17320728090843178203

MojoGrimoire.Core.entriesField 13470830320684516676

MojoGrimoire.Core.tableField 10718768368379415194

MojoGrimoire.Core.entryValue 17835574313657743201

MojoGrimoire.Core.dictCall 16917814273420483728

MojoGrimoire.Core.literalMethod 8295479410554209327

MojoGrimoire.Core.copyingLookups 12769608295199296786

MojoGrimoire.Core.constrainedLookup 8123758007501323528

MojoGrimoire.Core.constrainedMethod 9018075964600125945
```
