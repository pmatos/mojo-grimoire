import VersoManual
import MojoGrimoire.Soundness.InitializerRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading a receiver field" =>

:::moduleDocs
:::

A read can use a field already filled while a sibling is still blank.

:::readable MojoGrimoire.Soundness.requireInitLive MojoGrimoire.Soundness.ReceiverFrame.read
Successful lifetime validation of a read on a reachable path establishes that the part being read is initialized. Reading or copying a scalar field of `self` gives its declared type and preserves the surrounding bindings.
:::

:::readable MojoGrimoire.Soundness.readReceiverField
If the receiver has its declared shape and every blank slot is covered by a pending path, the initialized field gives a whole scalar of its declared type. Reading it leaves the machine unchanged or exhausts the evaluation budget.
:::

```pins
MojoGrimoire.Soundness.requireInitLive 7543319545976933313

MojoGrimoire.Soundness.ReceiverFrame.read 1051320881396998696

MojoGrimoire.Soundness.readReceiverField 16258306716328173007
```
