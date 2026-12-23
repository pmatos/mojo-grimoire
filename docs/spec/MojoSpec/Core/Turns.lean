import VersoManual
import MojoGrimoire.Core.Turns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.Turns` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The order of the arguments of a call: readable blocks" =>

:::moduleDocs
:::

A call may give its arguments by name in another order than that of the
parameters, `f(b=e1, a=e2)`. The *turns* of its arguments are, for each one
as the text gives them, the index of its parameter.

:::readable MojoGrimoire.Core.turnedCallee MojoGrimoire.Core.calleeTurns MojoGrimoire.Core.calleeName
*Definition: a call with turns.* The callee of a call whose arguments do not
stand in the order of the parameters carries their turns. A call whose
arguments stand in that order has none.
:::

:::readable MojoGrimoire.Core.inText MojoGrimoire.Core.inTurn MojoGrimoire.Core.turnsAfter
*Definition: the two orders.* What belongs to each parameter can be listed in
the order of the arguments, and what belongs to each argument in the order of
the parameters. Entries past those with a turn keep their place, and so does a
receiver before the arguments.
:::

```pins

MojoGrimoire.Core.turnedCallee 13536136231912654390

MojoGrimoire.Core.calleeTurns 7279339387113731797

MojoGrimoire.Core.calleeName 17321784693752583513

MojoGrimoire.Core.inText 12210371416763279989

MojoGrimoire.Core.inTurn 11476761656847626335

MojoGrimoire.Core.turnsAfter 6891328712044107317
```
