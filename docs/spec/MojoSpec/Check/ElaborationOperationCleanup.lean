import VersoManual
import MojoGrimoire.Check.ElaborationOperationCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction around ordinary operations" =>

:::moduleDocs (fingerprint := "10779378916726214634")
:::

:::readable MojoGrimoire.Check.RootCleanup.noCall MojoGrimoire.Check.RootCleanup.prePlain MojoGrimoire.Check.RootCleanup.pre_noCall MojoGrimoire.Check.RootCleanup.end_pre (fingerprint := "2195221870103148117")
An operation's pre-operation group acts directly on its scheduled places unless it is a call, a method call or a copy, which release a target through a reference; a copy does so only in place, and with an empty group every operation has no pre-call release to validate.
:::

:::readable MojoGrimoire.Check.RootCleanup.recheck_with_pre MojoGrimoire.Check.RootCleanup.recheck_before_after (fingerprint := "13222556938831480656")
Consider a non-binary operation that yields a value immediately. If its combined before-and-after list consists of distinct readable owned roots, those destructions retain its result type. A call with a nonempty before-list must also admit every retained argument at entry.
:::

:::readable MojoGrimoire.Check.RootCleanup.opAt_with_pre MojoGrimoire.Check.RootCleanup.opAt_rechecks (fingerprint := "7670445796608584371")
The last-use schedule places dying parameters ahead of other values. At the top of a statement it also respects the origins of a returned reference and limits ordinary post-operation cleanup to the hidden temporaries in the expression. Every selected item ends once in that order. This claim assumes that the input schedule consists of distinct readable owned roots.
:::
