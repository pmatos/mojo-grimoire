import VersoManual
import MojoGrimoire.Check.ElaborationOperationCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction around ordinary operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.RootCleanup.noCall MojoGrimoire.Check.RootCleanup.prePlain MojoGrimoire.Check.RootCleanup.pre_noCall MojoGrimoire.Check.RootCleanup.end_pre
An operation's pre-operation group acts directly on its scheduled places unless it is a call, a method call or a copy, which release a target through a reference; a copy does so only in place, and with an empty group every operation has no pre-call release to validate.
:::

:::readable MojoGrimoire.Check.RootCleanup.recheck_with_pre MojoGrimoire.Check.RootCleanup.recheck_before_after
Consider a non-binary operation that yields a value immediately. If its combined before-and-after list consists of distinct readable owned roots, those destructions retain its result type. A call with a nonempty before-list must also admit every retained argument at entry.
:::

:::readable MojoGrimoire.Check.RootCleanup.opAt_with_pre MojoGrimoire.Check.RootCleanup.opAt_rechecks
The last-use schedule places dying parameters ahead of other values. At the top of a statement it also respects the origins of a returned reference and limits ordinary post-operation cleanup to the hidden temporaries in the expression. Every selected item ends once in that order. This claim assumes that the input schedule consists of distinct readable owned roots.
:::

```pins
MojoGrimoire.Check.RootCleanup.noCall 12528106751855106338

MojoGrimoire.Check.RootCleanup.prePlain 5552804199312224468

MojoGrimoire.Check.RootCleanup.pre_noCall 15260565670080981685

MojoGrimoire.Check.RootCleanup.end_pre 16346680363991119730

MojoGrimoire.Check.RootCleanup.recheck_with_pre 9376941660111450899

MojoGrimoire.Check.RootCleanup.recheck_before_after 12205687880558169940

MojoGrimoire.Check.RootCleanup.opAt_with_pre 6288810804849345788

MojoGrimoire.Check.RootCleanup.opAt_rechecks 14472992552171971852
```
