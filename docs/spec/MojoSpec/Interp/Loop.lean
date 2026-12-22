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

:::readable MojoGrimoire.Interp.rangeStep (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Interp.readCursor) (pin := MojoGrimoire.Interp.writePosition) (pin := MojoGrimoire.Core.IntRange.hasNext) (pin := MojoGrimoire.Core.IntRange.advance?) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided) (pin := MojoGrimoire.Core.IntBounds.position)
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

:::readable MojoGrimoire.Interp.protectedEnv MojoGrimoire.Interp.frameMark MojoGrimoire.Interp.unwindOrder MojoGrimoire.Interp.topCall MojoGrimoire.Interp.leadingDrops MojoGrimoire.Interp.unwindStep
*Leaving a protected scope.* When a return or an error skips the end
of the block, destroy its remaining owned values. Preserve the outer
variables for the next clause. A mark separates the parameters of a body
from its locals. The parameters die first, the newest first, then what
the statement made for an operation that never ran, and then the
locals, the newest first by where they are declared, whatever the order in
which they were given their values. When the error comes from the callee
of the call at the top of the statement, the values that die right after
that statement die first, as the call's normal end would destroy them.
:::

:::readable MojoGrimoire.Interp.returnStmt
*Returning.* `return e` leaves the body with the reference that $`e`
names, in a function that returns a reference, and otherwise with the
value of $`e`; a bare `return` leaves it with no value.
:::

:::readable MojoGrimoire.Interp.runFinally MojoGrimoire.Interp.runHandler MojoGrimoire.Interp.runBranches
*Handling errors.* A `try` runs its body first. On an error it skips
the rest of that body and transfers control to `except`, binding the
error if the clause names it. On normal completion it runs `else`, if
present. An error in either clause propagates outward. Effects before
the error, including output, remain visible.

A `finally` suite runs once when control leaves, including on a return,
loop exit or error. The destructions that start it run only when an
error reached it: they end the values that the error, going on after
the suite, no longer needs. If it completes normally, the pending transfer
resumes. If it transfers control itself, that transfer takes precedence.
An exhausted evaluation budget, a failed bounds check or a request
outside the subset bypasses these clauses.
:::

```pins
MojoGrimoire.Interp.returnStmt 954742498610653723

MojoGrimoire.Interp.leadingDrops 11003293521278677510

MojoGrimoire.Interp.topCall 8868718706306831899

MojoGrimoire.Interp.unwindOrder 169842659895593131

MojoGrimoire.Interp.frameMark 5296716421579806943

MojoGrimoire.Interp.writePosition 10984158372297333679

MojoGrimoire.Interp.readCursor 426095161095804256

MojoGrimoire.Interp.rangeProgression 14123367396329351154

MojoGrimoire.Interp.unwindStep 16005867474848299273

MojoGrimoire.Interp.protectedEnv 13458309521516892540

MojoGrimoire.Interp.runBranches 16120924958817290133

MojoGrimoire.Interp.runHandler 340762239806645397

MojoGrimoire.Interp.runFinally 13052923349155671325

MojoGrimoire.Interp.iterate 13729767280888000017

MojoGrimoire.Interp.loopTest 9078752024560339923

MojoGrimoire.Interp.rangeStep 10830706772456834444

MojoGrimoire.Core.IntRange.hasNext 14319086674143674963

MojoGrimoire.Core.IntRange.advance? 6343130024982588761

MojoGrimoire.Core.IntRange.unit 16159984945676703313

MojoGrimoire.Core.RangeProgression.strided 16883737462748768113

MojoGrimoire.Core.IntBounds.position 13748053019653927803
```
