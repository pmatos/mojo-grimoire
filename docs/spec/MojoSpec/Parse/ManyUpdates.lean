import VersoManual
import MojoGrimoire.Parse.ManyUpdates
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Augmented assignments with several getters or setters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.manyParts? MojoGrimoire.Parse.manyOperands? MojoGrimoire.Parse.BodyScope.updateMany
*Rule: `q[…] op= e` with several getters or setters.* The indices are evaluated first,
each once, then $`e`. The getter is the declaration of `__getitem__` that fits the indices.
The operator changes the value that it gives, and the setter is the declaration of
`__setitem__` that fits the indices and that value, which it converts if it must. The same holds for `q[] op= e`, where
neither takes an index.
:::

```pins
MojoGrimoire.Parse.manyParts? 4031101605439711933

MojoGrimoire.Parse.manyOperands? 5630371633854544208

MojoGrimoire.Parse.BodyScope.updateMany 17039322770071746377
```
