import VersoManual
import MojoGrimoire.Interp.Unwind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading operands when a getter raises" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.searchTemps MojoGrimoire.Interp.dropOnRaise MojoGrimoire.Interp.releasing MojoGrimoire.Interp.loadOrRelease MojoGrimoire.Interp.dropArg MojoGrimoire.Interp.dropPendingArg MojoGrimoire.Interp.loadPending
*Rule: a getter that raises.* The getter of a subscript read late runs
once every operand of its operation is evaluated. When it raises, the
operation takes none of its operands, so the values made for them are
destroyed before the error goes on. What the getter and its index use
last dies first (`releasing`). Those already built or copied for the
operation die next, the last made first. The elements of one literal
die in their order. Then the values die that the evaluation of the other
operands made, again the last made first. A variable that was still to be
moved keeps its value and dies at the end of its own scope. In
`f([C(1)], e[0])`, where the getter of `e` raises, the list that holds
`C(1)` is already built, and `C(1)` is destroyed before a handler runs.
:::

:::readable MojoGrimoire.Interp.fieldwiseValue
*Fieldwise construction.* Evaluate the arguments in order. Read the
operands in the order given by `fieldRank`, pairing each with its declared
field. Narrow each value when storing it in the new struct. When a
getter raises, the values made for the fields are destroyed as those of a
call are.
:::

```pins
MojoGrimoire.Interp.searchTemps 11827158457213426093

MojoGrimoire.Interp.loadOrRelease 17721886170319410418

MojoGrimoire.Interp.dropArg 5308077904424387768

MojoGrimoire.Interp.dropPendingArg 9657809694139182340

MojoGrimoire.Interp.loadPending 11495041362948854933

MojoGrimoire.Interp.fieldwiseValue 6968187469502423385

MojoGrimoire.Interp.dropOnRaise 4333757272236511293

MojoGrimoire.Interp.releasing 7850869291647379489
```
