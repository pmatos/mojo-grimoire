import VersoManual
import MojoGrimoire.Check.ElaborationWrapsSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Releases in the explicit form of a source expression" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.source_dropFree MojoGrimoire.Check.TypeCleanup.sourceList_dropFree MojoGrimoire.Check.TypeCleanup.sourcePlace_dropFree MojoGrimoire.Check.TypeCleanup.wrapTemp_dropFree MojoGrimoire.Check.TypeCleanup.wrapLateGetters_dropFree MojoGrimoire.Check.TypeCleanup.tempExpr_dropFree MojoGrimoire.Check.TypeCleanup.tempPlace_dropFree MojoGrimoire.Check.TypeCleanup.tempArgs_dropFree MojoGrimoire.Check.TypeCleanup.elaborated_wraps
A source expression, operand list or place is free of releases, and naming temporaries adds none. So for a source expression, the second pass wraps what the first gives.
:::

```pins
MojoGrimoire.Check.TypeCleanup.source_dropFree 3328040509894395357

MojoGrimoire.Check.TypeCleanup.sourceList_dropFree 10045338692688653586

MojoGrimoire.Check.TypeCleanup.sourcePlace_dropFree 629860875255355175

MojoGrimoire.Check.TypeCleanup.wrapTemp_dropFree 5127982253430483691

MojoGrimoire.Check.TypeCleanup.tempExpr_dropFree 14961930823041843627

MojoGrimoire.Check.TypeCleanup.tempPlace_dropFree 10828223266486395053

MojoGrimoire.Check.TypeCleanup.tempArgs_dropFree 11336232942541353730

MojoGrimoire.Check.TypeCleanup.elaborated_wraps 13276765709130717822

MojoGrimoire.Check.TypeCleanup.wrapLateGetters_dropFree 14954306205921993778
```
