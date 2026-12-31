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

:::readable MojoGrimoire.Interp.maxDepth MojoGrimoire.Interp.heldOutput MojoGrimoire.Interp.lastOutput MojoGrimoire.Interp.lastOutput_none MojoGrimoire.Interp.runMainIn MojoGrimoire.Interp.runMainIn.runs MojoGrimoire.Interp.runMainIn.runs_once MojoGrimoire.Interp.runMainIn.outcome MojoGrimoire.Interp.runMain MojoGrimoire.Interp.wholeOutput MojoGrimoire.Interp.runIn MojoGrimoire.Interp.run
*Definition: running.* When a program is accepted, execution uses the same explicit bodies as instantiation. It calls `main` on an empty machine with the fuel given,
and gives turns to the threads that it makes,
its steps of evaluation allowed to nest 2,700,000 levels deep unless the
caller allows another depth. Reaching an operation outside the subset
ends the run with the reason for that limit. A run that `exit` stops has finished
when the last eight bits of the code are 0, and has failed otherwise. A run starts in some
surroundings, and leaves them as the program changed them. Unless the caller
gives others, nothing surrounds it. What C functions wrote to the output and C
still holds comes out at the end of the run, to what has the number 1 by then, after the functions that the program left for
the end were called. When that is a copy of the standard error output, the output does not have it. When it is a pipe that nobody can read, the run fails with the status 141 instead, and one with no
room for it is outside the subset. A run that ends by `abort` or by a signal loses what C holds. A program that starts itself again runs from the start, in the
surroundings that it left and with an empty machine. It does so at most as many times
as there is fuel.
An output that ends inside a character is no text, and is outside the subset.
:::

:::readable MojoGrimoire.Interp.printedLines MojoGrimoire.Interp.printedText MojoGrimoire.Interp.runText
*Definition: the lines printed.* The output of a run is the text that its `print`
calls write, one after the other, split into lines. The last line may have no
end, as after `print("a", end="")`. The lines alone do not show this, and the
whole text (`runText`) does.
:::

```pins
MojoGrimoire.Interp.Outcome 6449359957949675572

MojoGrimoire.Interp.execStmt_expr 10657113814583821464

MojoGrimoire.Interp.execStmt_expr_place 773545570272389804

MojoGrimoire.Interp.execStmt_expr_place_succ 4943979455913061873

MojoGrimoire.Interp.execStmt_expr_transfer 3627662057858094571

MojoGrimoire.Interp.execStmt_expr_other 939796228056477396

MojoGrimoire.Interp.maxDepth 1001371613839795998

MojoGrimoire.Interp.runMain 1744322073690015695

MojoGrimoire.Interp.run 18087085347457335264

MojoGrimoire.Interp.placeResult 13570228524168689106

MojoGrimoire.Interp.placePart 6335671427953712727

MojoGrimoire.Interp.printedLines 5917512577899096102

MojoGrimoire.Interp.runText 16483371409331907317

MojoGrimoire.Interp.runMainIn 7729065074779691650

MojoGrimoire.Interp.runMainIn.outcome 16773783323200806949

MojoGrimoire.Interp.runIn 12580353526514759875

MojoGrimoire.Interp.printedText 6900508209796822279

MojoGrimoire.Interp.runMainIn.runs 17853566421035575820

MojoGrimoire.Interp.runMainIn.runs_once 7557566826306275729

MojoGrimoire.Interp.wholeOutput 4183258235741217381

MojoGrimoire.Interp.heldOutput 12194598509184966972

MojoGrimoire.Interp.lastOutput 666407093906708695

MojoGrimoire.Interp.lastOutput_none 1911544252481409162
```
