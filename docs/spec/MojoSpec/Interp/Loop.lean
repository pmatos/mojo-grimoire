import VersoManual
import MojoGrimoire.Interp.Loop
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Loop`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Loops: readable blocks" =>

:::moduleDocs
:::

How a loop runs: its test, an iteration of its body, and where a `break`
or a `continue` in the body goes.

:::readable MojoGrimoire.Interp.rangeCursor MojoGrimoire.Interp.rangeStep
*Taking an element of a range.* The cursor holds the remaining start,
excluded stop and step. The test succeeds when the remaining range
has a first element. The next iteration takes that element, then sets
the start to the second element if there is one, or the stop otherwise.
This avoids wrapping past either end of `Int`. By the time the body
starts, the cursor has advanced, so a `continue` skips no further
element and changing an alias of the counter leaves the sequence intact.
Taking a missing element raises `indexOutOfBounds`. A `for` loop always
tests for the element first.
:::

:::readable MojoGrimoire.Interp.iterate MojoGrimoire.Interp.loopTest
*Definition: a loop's steps.* A loop's test is evaluated; when it gives
$`\mathsf{True}`, the body runs once, in a scope of its own, and then the
test runs again, until it gives $`\mathsf{False}`. A $`\mathsf{break}`
in the body ends the loop there, and a $`\mathsf{continue}` goes on to
its next test. Either leaves only the innermost loop around it, and gives
back the levels of the call-depth budget that the steps it leaves held.
The values that the scopes it leaves own were destroyed before it, where
the destruction of values puts their ends.
:::

```pins
MojoGrimoire.Interp.iterate 17576804240599035327

MojoGrimoire.Interp.loopTest 9078752024560339923

MojoGrimoire.Interp.rangeCursor 17526507809247873816

MojoGrimoire.Interp.rangeStep 8928713650714948146
```
