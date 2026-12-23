import VersoManual
import MojoGrimoire.Interp.Run
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Run`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Running a program: readable blocks" =>

:::moduleDocs
:::

Running a program as Mojo would: validate it, make its destruction
explicit, and call `main`. The outcome is the class of error that rejects
a program, or the lines a run prints and how the run ends. A run is bounded by its fuel and by the depth
of its calls (`maxDepth`), so that every run ends with a result.

:::readable MojoGrimoire.Interp.Outcome
*Definition: outcomes.* Validation can reject a program with its first
error. An accepted program can finish, fail with a run-time error or
reach an operation outside the subset. Each of these three outcomes
keeps the lines printed up to that point. An error that escapes
`main` is a run-time failure.
:::

:::readable MojoGrimoire.Interp.execStmt_expr MojoGrimoire.Interp.execStmt_expr_place MojoGrimoire.Interp.execStmt_expr_place_succ MojoGrimoire.Interp.execStmt_expr_transfer MojoGrimoire.Interp.execStmt_expr_other (pin := MojoGrimoire.Interp.placeResult) (pin := MojoGrimoire.Interp.placePart)
*Definition: expression statements.* A place on a line of its own,
$`p\,\hat{}` included, is resolved without a copy or move. An index
still runs even when its result is discarded. Any other expression
is evaluated and its value is destroyed. A reference returned by a
call belongs to the values it points into and is left alone.
:::

:::readable MojoGrimoire.Interp.maxDepth MojoGrimoire.Interp.runMainAs MojoGrimoire.Interp.runMain MojoGrimoire.Interp.run
*Definition: running.* When a program is accepted, execution uses the same explicit bodies as instantiation. It calls `main` on an empty machine with the fuel given,
its steps of evaluation allowed to nest 2,700,000 levels deep unless the
caller allows another depth. Reaching an operation outside the subset
ends the run with the reason for that limit.
:::

:::readable MojoGrimoire.Interp.printedLines MojoGrimoire.Interp.runText
*Definition: the lines printed.* The output of a run is the text that its `print`
calls write, one after the other, split into lines. The last line may have no
end, as after `print("a", end="")`. The lines alone do not show this, and the
whole text (`runText`) does.
:::

```pins
MojoGrimoire.Interp.Outcome 6449359957949675572

MojoGrimoire.Interp.execStmt_expr 6689472952114209800

MojoGrimoire.Interp.execStmt_expr_place 11764760051944723852

MojoGrimoire.Interp.execStmt_expr_place_succ 16998811489635641208

MojoGrimoire.Interp.execStmt_expr_transfer 18121639611006441137

MojoGrimoire.Interp.execStmt_expr_other 17387989874682897947

MojoGrimoire.Interp.maxDepth 14172044907691050428

MojoGrimoire.Interp.runMain 4603436133242332849

MojoGrimoire.Interp.run 15979656164554628058

MojoGrimoire.Interp.placeResult 4799282669864729407

MojoGrimoire.Interp.placePart 11611937876996807550

MojoGrimoire.Interp.printedLines 15667394206046386810

MojoGrimoire.Interp.runMainAs 10484221223502591222

MojoGrimoire.Interp.runText 7126361051600511264
```
