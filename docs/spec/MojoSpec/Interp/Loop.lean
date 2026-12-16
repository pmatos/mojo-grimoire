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

:::readable MojoGrimoire.Interp.rangeStep (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Interp.readCursor) (pin := MojoGrimoire.Interp.writePosition) (pin := MojoGrimoire.Interp.rangeIntFits) (pin := MojoGrimoire.Core.wrap)
*Taking an element of a range.* The cursor is a copy of the range
as it was when the loop began. The test succeeds when the remaining range
has a first element. The next iteration takes that element, then sets
the position to the second element if there is one, or the stop otherwise.
The stored position wraps to `Int`. With no explicit stride a step can
take the cursor from `Int.MAX` to `Int.MIN`. An explicit stride stops
the cursor at the end if the step would pass it. A descending range
whose step was set to zero repeats its first element. By the time the body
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

:::readable MojoGrimoire.Interp.protectedEnv MojoGrimoire.Interp.unwindStep
*Leaving a protected scope.* When a return or an error skips the end
of the block, destroy its remaining owned locals. Preserve the outer
variables for the next clause.
:::

:::readable MojoGrimoire.Interp.runFinally MojoGrimoire.Interp.runHandler MojoGrimoire.Interp.runBranches
*Handling errors.* A `try` runs its body first. On an error it skips
the rest of that body and transfers control to `except`, binding the
error if the clause names it. On normal completion it runs `else`, if
present. An error in either clause propagates outward. Effects before
the error, including output, remain visible.

A `finally` suite runs once when control leaves, including on a return,
loop exit or error. If it completes normally, the pending transfer
resumes. If it transfers control itself, that transfer takes precedence.
An exhausted evaluation budget, a failed bounds check or a request
outside the subset bypasses these clauses.
:::

```pins
MojoGrimoire.Core.wrap 5192640480932598721

MojoGrimoire.Interp.writePosition 10984158372297333679

MojoGrimoire.Interp.readCursor 15569866676754632018

MojoGrimoire.Interp.rangeProgression 12951418016023378603

MojoGrimoire.Interp.unwindStep 17038359003023607173

MojoGrimoire.Interp.protectedEnv 13458309521516892540

MojoGrimoire.Interp.runBranches 13719936726594922044

MojoGrimoire.Interp.runHandler 3694463225994503270

MojoGrimoire.Interp.runFinally 10119125875473856955

MojoGrimoire.Interp.iterate 15798433950774846022

MojoGrimoire.Interp.loopTest 9078752024560339923

MojoGrimoire.Interp.rangeStep 6159668034697852270

MojoGrimoire.Interp.rangeIntFits 16860456495175695699
```
