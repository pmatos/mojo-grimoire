import VersoManual
import MojoGrimoire.Check.ElaborationDropArgWraps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped call arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_other MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_list MojoGrimoire.Check.TypeCleanup.mem_releasesIn_literalArg MojoGrimoire.Check.TypeCleanup.mem_releasesIn_argChecked MojoGrimoire.Check.TypeCleanup.wraps_literalArg MojoGrimoire.Check.TypeCleanup.wraps_argChecked
An argument that the explicit form wrapped in its inner literal's releases keeps its wrapping when it is read as the literal itself: only a wrapped list literal changes, and its inner is a literal. The releases of the stripped argument are among the releases of the argument.
:::

```pins
MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_other 6473270231254718151

MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_list 293314993515062174

MojoGrimoire.Check.TypeCleanup.mem_releasesIn_literalArg 3682013066011461680

MojoGrimoire.Check.TypeCleanup.mem_releasesIn_argChecked 17545972075856320762

MojoGrimoire.Check.TypeCleanup.wraps_literalArg 7285522275727795161

MojoGrimoire.Check.TypeCleanup.wraps_argChecked 16983485578379781253
```
