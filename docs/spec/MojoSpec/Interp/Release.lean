import VersoManual
import MojoGrimoire.Interp.Release
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Release`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Releases around expressions: readable blocks" =>

:::moduleDocs
:::

An expression can release places at several points during its evaluation.

:::readable MojoGrimoire.Interp.evalReleased
*Definition: releases around an operation.* An expression that is no call
or method call may hold places that die once its operands are read, before
it runs, places that die once it is done, and places that die after the
temporaries it borrows end. A copy runs the first group before it reads its
source, and the second and third after it; every other expression reads
itself first and then runs all three groups in that order.
:::

:::readable MojoGrimoire.Interp.callTemps MojoGrimoire.Interp.finishCall
*Releases on return from a call.* Each explicit argument may fill hidden
places that live until the call returns. Their order in that argument
is the order in which the places are filled. A call through a function
value uses the same rule as a direct call. The callee and the receiver
are separate from the explicit arguments.

On return, release the places that die at that point. If the result is
discarded, destroy it next. Write back mutable element temporaries and
destroy argument temporaries and hidden places in reverse creation order.
:::

```pins
MojoGrimoire.Interp.finishCall 6773953097147056531

MojoGrimoire.Interp.callTemps 6719791723918823796

MojoGrimoire.Interp.evalReleased 6828485846186438101
```
