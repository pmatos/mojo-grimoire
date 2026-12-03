import VersoManual
import MojoGrimoire.Soundness.ReadOnly
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Read-only evaluation" =>

:::moduleDocs (fingerprint := "8677654134901042084")
:::

A read may produce a value or exhaust a resource budget. When it produces a value, the store and the available stack depth are preserved.

:::readable MojoGrimoire.Soundness.runReadBind MojoGrimoire.Soundness.ReadsAs.bind (fingerprint := "8191766536652437595")
When evaluation succeeds, its result and the resulting machine enter the next computation. A read preserves the machine, and budget exhaustion stops the sequence.
:::

:::readable MojoGrimoire.Soundness.ReadsAs.pure MojoGrimoire.Soundness.ReadsAs.out MojoGrimoire.Soundness.ReadOnly MojoGrimoire.Soundness.ReadOnly.pure MojoGrimoire.Soundness.ReadOnly.out MojoGrimoire.Soundness.ReadOnly.bind (fingerprint := "15249611717267458396")
At any starting depth a read may finish with its specified result or exhaust its budget. Returning a value, reporting exhaustion and sequencing two reads satisfy this condition.
:::

:::readable MojoGrimoire.Soundness.releaseRead MojoGrimoire.Soundness.runReadNested MojoGrimoire.Soundness.ReadOnly.nested (fingerprint := "10527332415548904618")
Entering a nested operation charges its requested levels. A successful operation returns those levels to the machine. Too few levels stops the operation with a resource error.
:::

:::readable MojoGrimoire.Soundness.Gives MojoGrimoire.Soundness.Gives.pure MojoGrimoire.Soundness.Gives.out MojoGrimoire.Soundness.Gives.bind MojoGrimoire.Soundness.Gives.nested (fingerprint := "653982974820557098")
When only the type of the successful result matters, the read can be described by a postcondition on its value. This description also composes through sequencing and nesting.
:::
