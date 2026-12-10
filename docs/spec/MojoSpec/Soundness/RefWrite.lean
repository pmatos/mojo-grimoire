import VersoManual
import MojoGrimoire.Soundness.RefWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing through a reference in the frame" =>

:::moduleDocs
:::

A write through a reference to an `Int` or a `Bool`, `r = e`, where the only origin of `r` is a whole variable `y`, evaluates `e` and overwrites the cell of `y` with a scalar of the type of the reference. Where `y` is initialized, the variables in scope, their bindings and their states stay as they were, and the store changes only in cells of the variables in scope. A validated write records a change only and finds `y` initialized, so it keeps the shape of the frame and writes no variable whose state is tracked: `y` stays initialized, as it was.

:::readable MojoGrimoire.Soundness.Overwrites.setCell
Overwriting a cell that a variable of the scope names, and that holds a scalar, with a scalar of the same type overwrites the store for that scope.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.refAssign
*Theorem: writing through a reference in the frame.* Let `r` be a reference to an `Int` or a `Bool` whose only origin is a whole variable `y` that is initialized, and which may point into no temporary, and let `e` be a scalar expression of the type of `r`. Then `r = e` keeps the variables in scope and their states, and changes only cells of the variables in scope.
:::

:::readable MojoGrimoire.Soundness.assignVar_found
The assignment `x = e` is rejected where no variable named `x` is in scope.
:::

:::readable MojoGrimoire.Soundness.checkedRefAssignStmt
*Theorem: validated writes through a reference run.* Let `r` be a reference of the function and `e` a scalar operand of the shared grammar, and let `r = e` be validated. Then where ownership is validated it runs, keeping the variables in scope and their states; it writes no variable whose state is tracked, and keeps reachability, the phase and which checks are on.
:::

```pins
MojoGrimoire.Soundness.Overwrites.setCell 8957986056121960677

MojoGrimoire.Soundness.RunsStmt.refAssign 1598825184675649938

MojoGrimoire.Soundness.assignVar_found 3868807832382576646

MojoGrimoire.Soundness.checkedRefAssignStmt 12037868510865627159
```
