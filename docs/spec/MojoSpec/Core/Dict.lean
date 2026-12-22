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
a comparison of tuples whose elements lack it.
:::

```pins

MojoGrimoire.Core.isDictTy 13511875051659932201

MojoGrimoire.Core.entriesField 14323983811846389401

MojoGrimoire.Core.tableField 12695213650415153508

MojoGrimoire.Core.entryValue 13309708648136841910

MojoGrimoire.Core.dictCall 4274552373811362366

MojoGrimoire.Core.literalMethod 5900198621594901999

MojoGrimoire.Core.copyingLookups 16087930300911767212

MojoGrimoire.Core.constrainedLookup 17296649471486546439

MojoGrimoire.Core.constrainedMethod 3285605879850895717
```
