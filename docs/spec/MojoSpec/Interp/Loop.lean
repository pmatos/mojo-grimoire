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

:::readable MojoGrimoire.Interp.rangeStep (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Interp.readCursor) (pin := MojoGrimoire.Interp.writePosition) (pin := MojoGrimoire.Core.IntRange.hasNext) (pin := MojoGrimoire.Core.IntRange.advance?) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided) (pin := MojoGrimoire.Core.IntBounds.position) (pin := MojoGrimoire.Interp.rangeState) (pin := MojoGrimoire.Interp.writeIdx) (pin := MojoGrimoire.Interp.floatRangeHasNext) (pin := MojoGrimoire.Core.FloatRange.element)
*Taking an element of a range.* The cursor is a copy of the range
as it was when the loop began. The test succeeds when the remaining range
has a first element. The next iteration takes that element, then sets
the position to the second element if there is one, or the stop otherwise.
The stored position wraps to the type of the elements. With no explicit
stride a step can take the cursor of `Int`s from `Int.MAX` to `Int.MIN`. An explicit stride stops
the cursor at the end if the step would pass it. A descending range
whose step was set to zero repeats its first element. A range of
floating-point numbers counts the elements taken in the field `idx`, and
the test compares that with their number. By the time the body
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
from its locals. The value of a pending `return` dies first, then the
parameters, the newest first, then what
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

:::readable MojoGrimoire.Interp.completion MojoGrimoire.Interp.runCleanup MojoGrimoire.Interp.Signal.way? MojoGrimoire.Interp.holdingResult MojoGrimoire.Interp.runHandler MojoGrimoire.Interp.runBranches
*Handling errors.* A `try` runs its body first. On an error it skips
the rest of that body and transfers control to `except`, binding the
error if the clause names it. On normal completion it runs `else`, if
present. An error in either clause propagates outward. Effects before
the error, including output, remain visible.

A `finally` suite runs once when control leaves, including on a return,
loop exit or error, and destroys what dies on the way that control took.
The value of a `return` is made before the suite runs and waits for it: a
change that the suite makes to the variable that the `return` named leaves
the value as it was. If it completes normally, the pending transfer
resumes. If it transfers control itself, that transfer takes precedence, and the
value that waited is destroyed.

In a `with` whose `__exit__` takes errors, an error of the body goes to that
method, and any other end of the body runs the plain `__exit__` as a cleanup.
An exhausted evaluation budget, a failed bounds check or a request
outside the subset bypasses these clauses.
:::

```pins
MojoGrimoire.Interp.returnStmt 954742498610653723

MojoGrimoire.Interp.leadingDrops 11003293521278677510

MojoGrimoire.Interp.topCall 8868718706306831899

MojoGrimoire.Interp.unwindOrder 701821301844676659

MojoGrimoire.Interp.frameMark 5296716421579806943

MojoGrimoire.Interp.writePosition 5553105517048079350

MojoGrimoire.Interp.readCursor 8634682914956277550

MojoGrimoire.Interp.rangeProgression 14453243320177275772

MojoGrimoire.Interp.unwindStep 16005867474848299273

MojoGrimoire.Interp.protectedEnv 13458309521516892540

MojoGrimoire.Interp.runBranches 14941250533889906479

MojoGrimoire.Interp.runHandler 6143803871213302476

MojoGrimoire.Interp.iterate 13729767280888000017

MojoGrimoire.Interp.loopTest 9078752024560339923

MojoGrimoire.Interp.rangeStep 8098325096590294639

MojoGrimoire.Core.IntRange.hasNext 14319086674143674963

MojoGrimoire.Core.IntRange.advance? 6343130024982588761

MojoGrimoire.Core.IntRange.unit 16159984945676703313

MojoGrimoire.Core.RangeProgression.strided 16883737462748768113

MojoGrimoire.Core.IntBounds.position 13748053019653927803

MojoGrimoire.Interp.rangeState 12520462331852613158

MojoGrimoire.Interp.writeIdx 18003548105328976140

MojoGrimoire.Interp.floatRangeHasNext 862178625486403873

MojoGrimoire.Core.FloatRange.element 1355933606220402694

MojoGrimoire.Interp.Signal.way? 12749210832130034026

MojoGrimoire.Interp.holdingResult 13335066315663407200

MojoGrimoire.Interp.completion 2788323424676359233

MojoGrimoire.Interp.runCleanup 4930485879672142211
```
