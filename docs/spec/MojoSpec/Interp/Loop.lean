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

:::readable MojoGrimoire.Interp.iterate MojoGrimoire.Interp.loopTest MojoGrimoire.Interp.loopTest_eq
*Definition: a loop's steps.* A loop's test is evaluated; when it gives
$`\mathsf{True}`, the body runs once, in a scope of its own, and then the
test runs again, until it gives $`\mathsf{False}`. A $`\mathsf{break}`
in the body ends the loop there, and a $`\mathsf{continue}` goes on to
its next test. Either leaves only the innermost loop around it, and gives
back the levels of the call-depth budget that the steps it leaves held.
The values that the scopes it leaves own were destroyed before it, where
the destruction of values puts their ends.
:::

:::readable MojoGrimoire.Interp.protectedEnv MojoGrimoire.Interp.frameMark MojoGrimoire.Interp.unwindOrder MojoGrimoire.Interp.innermost MojoGrimoire.Interp.topCall MojoGrimoire.Interp.leadingDrops MojoGrimoire.Interp.dropFields MojoGrimoire.Interp.dropPresent MojoGrimoire.Interp.fieldByField MojoGrimoire.Interp.diesRaised MojoGrimoire.Interp.leaveRaised MojoGrimoire.Interp.unwindStep
*Leaving a protected scope.* When a return or an error skips the end
of the block, destroy its remaining owned values. Preserve the outer
variables for the next clause. A mark separates the parameters of a body
from its locals. The value of a pending `return` dies first, then the
parameters, the newest first, then what
the statement made for an operation that never ran, and then the
locals, the newest first by where they are declared, whatever the order in
which they were given their values. That holds whatever the destructors of the
parameters call. When the error comes from the callee
of the call at the top of the statement, the values that die right after
that statement die first, as the call's normal end would destroy them, but for
the value that the statement never stored. A part of a variable that is
still whole does not die there: it would end only because the statements after
the call assign it again, and the error never gets to them (`diesRaised`).

An error also ends what a `deinit` parameter and the `self` of an
initializer still hold, field by field, since neither has a destructor to
run, and the value that an `out` parameter was given (`leaveRaised`).

Cleanup that runs only when a value is there skips a value that holds
nothing. A struct that an error out of its initializer leaves partly built
destroys only the fields it holds, in the order of the fields.
:::

:::readable MojoGrimoire.Interp.returnStmt
*Returning.* `return e` leaves the body with the reference that $`e`
names, in a function that returns a reference, and otherwise with the
value of $`e`; a bare `return` leaves it with no value.
:::

:::readable MojoGrimoire.Interp.completion MojoGrimoire.Interp.runCleanup MojoGrimoire.Interp.Signal.way? MojoGrimoire.Interp.holdingResult MojoGrimoire.Interp.runHandler MojoGrimoire.Interp.runCases MojoGrimoire.Interp.runBranches
*Handling errors.* A `try` runs its body first. On an error it skips
the rest of that body and transfers control to `except`, binding the
error if the clause names it, with its type. On normal completion it runs `else`, if
present. An error in either clause propagates outward. Effects before
the error, including output, remain visible.

A `finally` suite runs once when control leaves, including on a return,
loop exit or error, and destroys what dies on the way that control took.
The value of a `return` is made before the suite runs and waits for it: a
change that the suite makes to the variable that the `return` named leaves
the value as it was. If it completes normally, the pending transfer
resumes. If it transfers control itself, that transfer takes precedence, and the
value that waited is destroyed.
A case of a `match` runs first, and the cases after it only when it fails.

In a `with` whose `__exit__` takes errors, an error of the body goes to that
method, and any other end of the body runs the plain `__exit__` as a cleanup.
An exhausted evaluation budget, a failed bounds check or a request
outside the subset bypasses these clauses.
:::

```pins
MojoGrimoire.Interp.returnStmt 9961088903266673563

MojoGrimoire.Interp.leadingDrops 16519393379777648078

MojoGrimoire.Interp.topCall 5253136287851344096

MojoGrimoire.Interp.unwindOrder 9458046489326294822

MojoGrimoire.Interp.frameMark 876887972255189670

MojoGrimoire.Interp.writePosition 5237825300598352927

MojoGrimoire.Interp.readCursor 14359296742855638920

MojoGrimoire.Interp.rangeProgression 17174149239844120784

MojoGrimoire.Interp.unwindStep 113656791508304513

MojoGrimoire.Interp.protectedEnv 13634367684228876818

MojoGrimoire.Interp.runBranches 2202469888017549876

MojoGrimoire.Interp.runHandler 12274264589405373511

MojoGrimoire.Interp.iterate 10065702915195399555

MojoGrimoire.Interp.loopTest 8710241517441070391

MojoGrimoire.Interp.rangeStep 2281086885268958234

MojoGrimoire.Core.IntRange.hasNext 13261181198450487577

MojoGrimoire.Core.IntRange.advance? 2466843140798741563

MojoGrimoire.Core.IntRange.unit 7102963864985044211

MojoGrimoire.Core.RangeProgression.strided 15996876423554781664

MojoGrimoire.Core.IntBounds.position 14101872852544671840

MojoGrimoire.Interp.rangeState 12023782327815882788

MojoGrimoire.Interp.writeIdx 1656748759008456016

MojoGrimoire.Interp.floatRangeHasNext 18107128456720170497

MojoGrimoire.Core.FloatRange.element 3072847740567748215

MojoGrimoire.Interp.Signal.way? 15527144293660987763

MojoGrimoire.Interp.holdingResult 11405247087998122624

MojoGrimoire.Interp.dropFields 3830563019091109979

MojoGrimoire.Interp.dropPresent 17894885997121352306

MojoGrimoire.Interp.fieldByField 10455542094120755258

MojoGrimoire.Interp.diesRaised 218872062856226468

MojoGrimoire.Interp.leaveRaised 588996525188085347

MojoGrimoire.Interp.completion 1116431021177563688

MojoGrimoire.Interp.runCleanup 3027225114796857302

MojoGrimoire.Interp.runCases 15874745916410871483

MojoGrimoire.Interp.innermost 13802423614057213556

MojoGrimoire.Interp.loopTest_eq 7121328529393542751
```
