import VersoManual
import MojoGrimoire.Soundness.ReadOnly
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Read-only evaluation" =>

:::moduleDocs
:::

A read may produce a value or exhaust a resource budget. When it produces a value, the store and the available stack depth are preserved.

:::readable MojoGrimoire.Soundness.runReadBind MojoGrimoire.Soundness.ReadsAs.bind
When evaluation succeeds, its result and the resulting machine enter the next computation. A read preserves the machine, and budget exhaustion stops the sequence.
:::

:::readable MojoGrimoire.Soundness.ReadOnly MojoGrimoire.Soundness.ReadOnly.pure MojoGrimoire.Soundness.ReadOnly.out MojoGrimoire.Soundness.ReadOnly.bind
At any starting depth a read may finish with its specified result or exhaust its budget. Returning a value, reporting exhaustion and sequencing two reads satisfy this condition.
:::

:::readable MojoGrimoire.Soundness.releaseRead MojoGrimoire.Soundness.runReadNested MojoGrimoire.Soundness.ReadOnly.nested
Entering a nested operation charges its requested levels. A successful operation returns those levels to the machine. Too few levels stops the operation with a resource error.
:::

:::readable MojoGrimoire.Soundness.Gives MojoGrimoire.Soundness.Gives.pure MojoGrimoire.Soundness.Gives.out MojoGrimoire.Soundness.Gives.bind MojoGrimoire.Soundness.Gives.nested
When only the type of the successful result matters, the read can be described by a postcondition on its value. This description also composes through sequencing and nesting.
:::

```pins
MojoGrimoire.Soundness.runReadBind 7758385959902848455

MojoGrimoire.Soundness.ReadsAs.bind 17130454883684878619

MojoGrimoire.Soundness.ReadOnly 7418603119533116862

MojoGrimoire.Soundness.ReadOnly.pure 8114247820999443449

MojoGrimoire.Soundness.ReadOnly.out 6253518664110643567

MojoGrimoire.Soundness.ReadOnly.bind 15410705760853369598

MojoGrimoire.Soundness.releaseRead 18287696768991548193

MojoGrimoire.Soundness.runReadNested 16839014775826833951

MojoGrimoire.Soundness.ReadOnly.nested 12649056145405603228

MojoGrimoire.Soundness.Gives 12665502417547641846

MojoGrimoire.Soundness.Gives.pure 1230604804753386472

MojoGrimoire.Soundness.Gives.out 4522036176020805715

MojoGrimoire.Soundness.Gives.bind 4217244404916876604

MojoGrimoire.Soundness.Gives.nested 1661204316944084563
```
