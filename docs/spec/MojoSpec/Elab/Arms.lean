import VersoManual
import MojoGrimoire.Elab.Arms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Arms`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Completing branches and loops: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.elabCleanup MojoGrimoire.Elab.atWay
*Definition: the copies of a cleanup.* The explicit cleanup of a `finally`
has one copy for each way out of its body and one for the normal end. Each
is made explicit with the slots live where its way goes on to. When an error
enters the cleanup, the values that neither the cleanup nor the rest of the
error's way uses die first. When a `return` enters it and the cleanup always
leaves another way, the value of the `return` dies first. On the normal end,
a value that only an error would still use dies first.
:::

:::readable MojoGrimoire.Elab.elabIfWith MojoGrimoire.Elab.firstArm MojoGrimoire.Elab.edgesLive MojoGrimoire.Elab.elabLoopWith MojoGrimoire.Elab.testOrder
*Definition: branch and loop completion.* A branch combines the live slots
of its two arms, makes the condition's destruction explicit, and releases
values on each edge in ownership order. A slot that dies as the run takes one
of two ways must be whole there, so its assigned parts live until the condition
is read (`edgesLive`). What the condition itself reads for the last time dies first, and
then what only the other way reads, whatever their declarations (`testOrder`). A value that dies when a case of a `match` fails dies
before the jump to the cases after it. In a protected body, a statement that
raises goes to the slots live where the handler starts, or to
those live where the cleanup starts when the error goes on after it, so
the values that neither reads die before the error leaves. The normal end of
the body goes on to the cleanup or to the `else` clause, when there is one. A `return`, a
`break` and a `continue` in the body of a `finally` go to those live where
the cleanup starts when that way goes on after it, and the cleanup has a
copy for each way (`elabCleanup`). An error in the `else` clause of a `try` goes to those live where one
of the whole `try` goes. A branch that a literal condition rules out keeps
nothing alive (`runArms`). On a raise, any value
that remains in a slot that the handler does not need dies before
the handler begins, except one that a `finally` around it still uses
when the error goes on (`spareFor`). Both releases skip slots that are already empty.

A loop excludes temporaries of its test from the next iteration's live
slots. Its body uses its own destinations for `break` and `continue`; an
error or a `return` in it goes where it would go from the loop.
A Boolean reference returned by the test keeps its origins until the
Boolean is read; the outgoing edges then release origins whose last use
was that test. A temporary of the test that the body keeps (`keepBlock`) dies
on the edge that leaves the loop. Values already consumed, destroyed or moved by the test
are not destroyed again along those edges.
:::

:::readable MojoGrimoire.Elab.raiseDrops MojoGrimoire.Elab.raiseDropsBlock MojoGrimoire.Elab.raisedGone
*Definition: values of the body that an error ends.* A variable from around
the `try` may get a value in the protected body that a later statement
of the body reads, and the handler does not. When a statement in between
raises, that value dies as the handler or the cleanup starts. Those values
are found where the ways of the errors in the body start, but for an error
that a `try` inside the body catches.
:::

```pins
MojoGrimoire.Elab.elabCleanup 14039388367422939858

MojoGrimoire.Elab.atWay 3047240621541220635

MojoGrimoire.Elab.elabIfWith 2657885980071922691

MojoGrimoire.Elab.firstArm 374996087020708865

MojoGrimoire.Elab.elabLoopWith 2672664290769927923

MojoGrimoire.Elab.edgesLive 11312884428250902518

MojoGrimoire.Elab.raiseDrops 6006661747346063747

MojoGrimoire.Elab.raiseDropsBlock 15352020925818800844

MojoGrimoire.Elab.raisedGone 2236689934203492161

MojoGrimoire.Elab.testOrder 11150411774349609813
```
