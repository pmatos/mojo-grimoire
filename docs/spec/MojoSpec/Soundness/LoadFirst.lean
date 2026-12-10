import VersoManual
import MojoGrimoire.Soundness.LoadFirst
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading the operands of an operation" =>

:::moduleDocs
:::

Once every operand of an operation, or every argument of a call, is evaluated, each is read into a value. The reads go in passes by rank. When every read only reads, and every rank is one of the passes, the values are those of the reads, whatever the order of the passes.

:::readable MojoGrimoire.Soundness.ReadOnly.forIn MojoGrimoire.Soundness.ReadOnly.mapM
A loop whose body only reads, and yields a state fixed by each element and the state it is given, only reads and gives the fold of those states. Applying a computation that only reads to each element of a list only reads, and gives the list of the values.
:::

:::readable MojoGrimoire.Soundness.fillPass MojoGrimoire.Soundness.fillPass_size MojoGrimoire.Soundness.fillPass_get MojoGrimoire.Soundness.loadFirst_read
Evaluated operands may be read in passes by rank. The pass of rank `r` writes, at the position of each operand of rank `r`, the value of that operand. A pass keeps the number of positions, and leaves every other position as it was. When reading each operand only reads and gives its value, and every rank is at most 3, reading the operands in passes 0 to 3 only reads and gives the value of each operand, at its position.
:::

```pins
MojoGrimoire.Soundness.ReadOnly.forIn 2329556617736170918

MojoGrimoire.Soundness.ReadOnly.mapM 11947322424855193121

MojoGrimoire.Soundness.fillPass 1432422628594366690

MojoGrimoire.Soundness.fillPass_size 14429716823117854294

MojoGrimoire.Soundness.fillPass_get 11901567486754285865

MojoGrimoire.Soundness.loadFirst_read 11461592504595263411
```
