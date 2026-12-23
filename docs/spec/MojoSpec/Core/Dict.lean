import VersoManual
import MojoGrimoire.Core.Dict
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of dictionaries" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.isDictTy MojoGrimoire.Core.entriesField MojoGrimoire.Core.tableField MojoGrimoire.Core.entryValue
*Definition: a type of dictionaries.* `Dict[K, V]` and `Set[T]` are types like that of a
struct, named by their text as a type of tuples is. A dictionary holds two
lists that no program can name: its pairs, in the order of the slots of its
hash table, and the table. A reference that a method of the dictionary
returns points into one of the pairs. A set holds its elements in the same way.
:::

:::readable MojoGrimoire.Core.dictCall MojoGrimoire.Core.setCall MojoGrimoire.Core.bracesCall MojoGrimoire.Core.setTypeCall MojoGrimoire.Core.literalMethod
*Definition: literals in braces.* Before its type is known, a literal
$`\{k_1 : v_1, \ldots, k_n : v_n\}` is a call whose arguments are all the keys and
then all the values. So the keys are evaluated first, left to right, and
then the values. Braces with no pair in them, `{}` among them, are another
such call, of the elements, and so is `Set(…)`.
:::

:::readable MojoGrimoire.Core.inCall MojoGrimoire.Core.notInCall
*Definition: `in` and `not in`.* Before the types of the operands are known,
`a in b` is a call of a function with that name, and `a not in b` of
another, which stands for `not (a in b)`.
:::

:::readable MojoGrimoire.Core.copyingLookups MojoGrimoire.Core.copyingSets MojoGrimoire.Core.constrainedLookup MojoGrimoire.Core.constrainedMethod
*Rule: methods that need copies.* `find`, `update`, `|`, `|=`, `==` and `!=`
copy or compare the pairs of a dictionary. One whose keys or values cannot
be copied does not have them, and calling one is a `violatedConstraint`, as is
a comparison of tuples whose elements lack it, or `==` and `!=` of variants. The same holds for every method
of a set that takes another set, even when it copies nothing.
:::

```pins

MojoGrimoire.Core.isDictTy 17320728090843178203

MojoGrimoire.Core.entriesField 13470830320684516676

MojoGrimoire.Core.tableField 10718768368379415194

MojoGrimoire.Core.entryValue 17835574313657743201

MojoGrimoire.Core.dictCall 16917814273420483728

MojoGrimoire.Core.literalMethod 8295479410554209327

MojoGrimoire.Core.copyingLookups 12769608295199296786

MojoGrimoire.Core.constrainedLookup 2917328499212536434

MojoGrimoire.Core.constrainedMethod 1297664749843614001

MojoGrimoire.Core.setCall 6002696378027110187

MojoGrimoire.Core.bracesCall 7538800058063889152

MojoGrimoire.Core.setTypeCall 4419436237858813317

MojoGrimoire.Core.inCall 13370227648203675311

MojoGrimoire.Core.notInCall 12362436597748203830

MojoGrimoire.Core.copyingSets 7250365542094946706
```
