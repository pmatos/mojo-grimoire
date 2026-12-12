import VersoManual
import MojoGrimoire.Soundness.ReceiverShape
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The shape of a receiver under construction" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.InitializerValue MojoGrimoire.Soundness.InitializerFields
During construction, a struct with fields has a slot for each declared field in declaration order. The same rule applies to nested structs. A type other than a struct, or a struct with no fields, may have a blank slot. Each scalar value present has its declared type.
:::

:::readable MojoGrimoire.Soundness.ReceiverPathReady
A receiver is ready for a list of pending paths when it has this layout and every blank slot at a declared field path lies at or below a pending path. A single pending path at the root covers every slot. An empty list requires all slots to be filled.
:::

```pins
MojoGrimoire.Soundness.InitializerValue 8123493177062937793

MojoGrimoire.Soundness.InitializerFields 5991509214464060683

MojoGrimoire.Soundness.ReceiverPathReady 7779960735838330634
```
