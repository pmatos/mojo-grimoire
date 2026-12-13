import VersoManual
import MojoGrimoire.Soundness.ScopedBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Leaving a function body" =>

:::moduleDocs
:::

The same limit on changes to struct cells applies whether control reaches the end of the function or leaves it early.

:::readable MojoGrimoire.Soundness.Confined.allow MojoGrimoire.Soundness.runScopedBody
Cleanup of owned variables leaves struct cells unchanged, so it respects any given set of permitted paths. A function that can fall through must have result type `None`. After cleanup it yields `None`. An explicit return already includes cleanup. On either successful exit the result has the declared type, and each borrow still denotes a complete value of its type.
:::

```pins
MojoGrimoire.Soundness.Confined.allow 145631706479640490

MojoGrimoire.Soundness.runScopedBody 2997652103242742648
```
