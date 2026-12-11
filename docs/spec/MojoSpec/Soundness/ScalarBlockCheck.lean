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
A valid sequence determines its runtime frame and the assignments it may make to existing variables. Both alternatives of a conditional must be valid, and its condition uses list variables and references only where the fragment allows. Their common initialization facts suffice to execute either selected arm. An arm that cannot finish normally takes no part in the join, and the conditional can finish only if one of its arms can.
:::

:::readable MojoGrimoire.Soundness.checkedStmtRun MojoGrimoire.Soundness.checkedBlockRun MojoGrimoire.Soundness.checkedScopeRun
In a program of the fragment of struct parameters, in a function whose parameters its arguments may be passed to, with no origin, a result `None`, `Int` or `Bool`, and given list variables, reference names and struct parameters, from a scope of the function, each statement of the fragment, a list declaration, a `ref` binding, a write through a reference, an expression statement and a `return` included, supplies the validation state for the remainder of its sequence, in either phase of validation, whether or not it is reachable. The remainder is reachable exactly when the sequence before it can finish normally. Leaving a nested scope discards its local declarations while retaining assignments to outer cells. A loop body may begin in different states on its first and later iterations.
:::

:::readable MojoGrimoire.Soundness.opStmt_ownExits MojoGrimoire.Soundness.opBlock_ownExits
A statement or a block of the fragment holds no `break` or `continue`, so a loop of the fragment is checked as one whose body has no loop exits of its own.
:::

```pins
MojoGrimoire.Soundness.CheckedScalarBlock 18122250444553163025

MojoGrimoire.Soundness.keptBranch 3676621129857176944

MojoGrimoire.Soundness.branchOneDead 1626896682587561707

MojoGrimoire.Soundness.branchOtherDead 14410219363305732167

MojoGrimoire.Soundness.CheckedScalarStmt.events 9743046725570601943

MojoGrimoire.Soundness.checkedBranchStmt 1337405498954663331

MojoGrimoire.Soundness.checkedStmtRun 10770865368369231164

MojoGrimoire.Soundness.checkedBlockRun 5583773495700621427

MojoGrimoire.Soundness.checkedScopeRun 12241773880959841687

MojoGrimoire.Soundness.opStmt_ownExits 8999907498343347481

MojoGrimoire.Soundness.opBlock_ownExits 9489665811332253911
```
