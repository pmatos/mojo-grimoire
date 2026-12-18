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
operands made, again the last made first. Appendix A lists the values that
are not destroyed yet. A value that an earlier getter returned and the
operation has not read yet dies with these. A variable that was still to be
moved keeps its value and dies at the end of its own scope. In
`f([C(1)], e[0])`, where the getter of `e` raises, the list that holds
`C(1)` is already built, and `C(1)` is destroyed before a handler runs.
:::

:::readable MojoGrimoire.Interp.fieldwiseValue
*Fieldwise construction.* Evaluate the arguments in order. Read the
operands in the order given by `fieldRank`, pairing each with its declared
field. A getter whose field takes no copy leaves what it returns to be
read with the other operands, as a call's does. Narrow each value when
storing it in the new struct. When a
getter raises, the values made for the fields are destroyed as those of a
call are.
:::

```pins
MojoGrimoire.Interp.searchTemps 11610595180032992269

MojoGrimoire.Interp.loadOrRelease 5846628861739829877

MojoGrimoire.Interp.dropArg 5308077904424387768

MojoGrimoire.Interp.dropPendingArg 9657809694139182340

MojoGrimoire.Interp.loadPending 4511784841935463823

MojoGrimoire.Interp.fieldwiseValue 9793190444297962888

MojoGrimoire.Interp.dropOnRaise 11565306323666702791

MojoGrimoire.Interp.releasing 13934134253988786468
```
