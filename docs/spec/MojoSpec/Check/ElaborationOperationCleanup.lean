import VersoManual
import MojoGrimoire.Check.ElaborationOperationCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction around ordinary operations" =>

:::moduleDocs (fingerprint := "3821923781719524211")
:::

:::readable MojoGrimoire.Check.RootCleanup.noCall MojoGrimoire.Check.RootCleanup.pre_noCall (fingerprint := "18275544736333468478")
For an operation other than a free or method call, the pre-operation group acts directly on its scheduled places. With an empty group, a free or method call also has no pre-call release to validate.
:::

:::readable MojoGrimoire.Check.RootCleanup.recheck_before_after (fingerprint := "14276988634515785203")
Consider a non-binary operation that yields a value immediately. If its combined before-and-after list consists of distinct readable owned roots, those destructions retain its result type. For free and method calls this result covers the empty before-list.
:::

:::readable MojoGrimoire.Check.RootCleanup.opAt_rechecks (fingerprint := "7179099516166566590")
The last-use schedule places dying parameters ahead of other values. At the top of a statement it also respects the origins of a returned reference and limits ordinary post-operation cleanup to the hidden temporaries in the expression. Every selected item ends once in that order. This claim assumes that the input schedule consists of distinct readable owned roots.
:::
