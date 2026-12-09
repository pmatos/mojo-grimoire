import VersoManual
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar blocks and nested scopes" =>

:::moduleDocs
:::

The guarantees for a scalar statement extend to sequences and nested lexical scopes. Code after a `return` is unreachable, and so is code after a conditional whose arms both return.

:::readable MojoGrimoire.Soundness.CheckedScalarBlock MojoGrimoire.Soundness.keptBranch MojoGrimoire.Soundness.branchOneDead MojoGrimoire.Soundness.branchOtherDead MojoGrimoire.Soundness.CheckedScalarStmt.events MojoGrimoire.Soundness.checkedBranchStmt
A valid sequence determines its runtime frame and the assignments it may make to existing variables. Both alternatives of a conditional must be valid, and its condition uses list variables only where the fragment allows. Their common initialization facts suffice to execute either selected arm. An arm that cannot finish normally takes no part in the join, and the conditional can finish only if one of its arms can.
:::

:::readable MojoGrimoire.Soundness.checkedStmtRun MojoGrimoire.Soundness.checkedBlockRun MojoGrimoire.Soundness.checkedScopeRun
In a program of the fragment of struct parameters, in a function whose parameters its arguments may be passed to, with no origin, a result `None`, `Int` or `Bool`, and given list variables and struct parameters, from a scope of the function, each statement of the fragment, a list declaration, an expression statement and a `return` included, supplies the validation state for the remainder of its sequence, in either phase of validation, whether or not it is reachable. The remainder is reachable exactly when the sequence before it can finish normally. Leaving a nested scope discards its local declarations while retaining assignments to outer cells. A loop body may begin in different states on its first and later iterations.
:::

```pins
MojoGrimoire.Soundness.CheckedScalarBlock 8467693537859847912

MojoGrimoire.Soundness.keptBranch 15684504530313014986

MojoGrimoire.Soundness.branchOneDead 2779228939474916563

MojoGrimoire.Soundness.branchOtherDead 13362748761572794456

MojoGrimoire.Soundness.CheckedScalarStmt.events 5127567535460235819

MojoGrimoire.Soundness.checkedBranchStmt 4456122037956525709

MojoGrimoire.Soundness.checkedStmtRun 3219209175393448922

MojoGrimoire.Soundness.checkedBlockRun 12731673438373015274

MojoGrimoire.Soundness.checkedScopeRun 5149611521383978487
```
