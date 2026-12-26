import VersoManual
import MojoGrimoire.Elab.LoopWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LoopWrites`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What an endless loop assigns: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.pathWrites MojoGrimoire.Elab.pathWritesBlock MojoGrimoire.Elab.loopWrites MojoGrimoire.Elab.caseWrites MojoGrimoire.Elab.bothWays
*Rule: what a `while True` assigns.* The body of a `while True` runs at least once.
So the places that it assigns before any `break` or `return` are
assigned whenever the loop is left. A path that starts the loop again, by `continue` or at the end of
the body, comes to the assignment later and does not count. When nothing reads the value that such a
place holds before the loop, it dies before the loop starts. In

```
var p = Pair(T(1), T(2))
while True:
    p.second = T(3)
    break
print(p.first.n)
```

the value `T(2)` dies right after `p` is made. With a `break` in front of the
assignment it lives on, since the loop may leave without a new value.

*Rule: what a `match` assigns.* A `match` tries its cases in order. A place
that every case assigns, each on all its paths, is assigned after the `match`, so the value
in it dies before the first case is tried. A case that fails leaves the
assignment to the cases after it.
:::

:::readable MojoGrimoire.Elab.assignsTo MojoGrimoire.Elab.assignsToBlock
*Definition: whether a block assigns a part of $`x`.* A place counts
when its root is $`x`, wherever an assignment that every path reaches may stand.
:::

```pins
MojoGrimoire.Elab.caseWrites 17571406899019218996

MojoGrimoire.Elab.bothWays 16992343228124554000

MojoGrimoire.Elab.pathWrites 2480091996813324727

MojoGrimoire.Elab.pathWritesBlock 10503189491707007766

MojoGrimoire.Elab.loopWrites 17339471392431367472

MojoGrimoire.Elab.assignsTo 14687464117868032464

MojoGrimoire.Elab.assignsToBlock 4543282431922291257
```
