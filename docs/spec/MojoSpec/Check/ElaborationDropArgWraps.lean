import VersoManual
import MojoGrimoire.Check.ElaborationDropArgWraps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped call arguments" =>

:::moduleDocs (fingerprint := "11080421375452806944")
:::

:::readable MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_other MojoGrimoire.Check.TypeCleanup.literalArg_withDropsOf_list MojoGrimoire.Check.TypeCleanup.mem_releasesIn_literalArg MojoGrimoire.Check.TypeCleanup.mem_releasesIn_argChecked MojoGrimoire.Check.TypeCleanup.wraps_literalArg MojoGrimoire.Check.TypeCleanup.wraps_argChecked (fingerprint := "18232860847572664420")
An argument that the explicit form wrapped in its inner literal's releases keeps its wrapping when it is read as the literal itself: only a wrapped list literal changes, and its inner is a literal. The releases of the stripped argument are among the releases of the argument.
:::
