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

:::readable MojoGrimoire.Elab.elabIfWith MojoGrimoire.Elab.firstArm MojoGrimoire.Elab.elabLoopWith
*Definition: branch and loop completion.* A branch combines the live slots
of its two arms, makes the condition's destruction explicit, and releases
values on each edge in ownership order. A value that dies when a case of a
`match` fails dies before the jump to the cases after it. A protected body also keeps the
values its handler or cleanup can read, and its `raise` statements go to
the slots live where the handler starts and after the statement, or to
those live where the cleanup starts when the error goes on after it, so
the values that neither reads die before the error leaves. A `return`, a
`break` and a `continue` in the body of a `finally` go to those live where
the cleanup starts when that way goes on after it, and the cleanup has a
copy for each way (`elabCleanup`). On the path that completes a
protected body, a value needed only by its handler dies right after the
body's last statement that may raise (`tryEarly`), or else when the body
completes; when no error of the body reaches the handler, the handler
keeps nothing alive and the body goes on with the slots live after the
statement. A branch that a literal condition rules out keeps nothing
alive either (`runArms`). On a raise, any value
that remains in a slot that the handler does not need dies before
the handler begins, except one that a `finally` around it still uses
when the error goes on (`spareFor`). Both releases skip slots that are already empty.

A loop excludes temporaries of its test from the next iteration's live
slots. Its body uses its own destinations for `break` and `continue`; an
error or a `return` in it goes where it would go from the loop.
A Boolean reference returned by the test keeps its origins until the
Boolean is read; the outgoing edges then release origins whose last use
was that test. Values already consumed, destroyed or moved by the test
are not destroyed again along those edges.
:::

```pins

MojoGrimoire.Elab.elabCleanup 7591312282057288726

MojoGrimoire.Elab.atWay 513377445007374667

MojoGrimoire.Elab.elabIfWith 17925081232629887028

MojoGrimoire.Elab.firstArm 374996087020708865

MojoGrimoire.Elab.elabLoopWith 9284420761283837458
```
