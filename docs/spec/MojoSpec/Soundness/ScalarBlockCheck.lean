import VersoManual
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar blocks and nested scopes" =>

:::moduleDocs (fingerprint := "2087195212675613212")
:::

The guarantees for a scalar statement extend to sequences and nested lexical scopes. Code after a `return` is unreachable, and so is code after a conditional whose arms both return.

:::readable MojoGrimoire.Soundness.CheckedScalarBlock MojoGrimoire.Soundness.keptBranch MojoGrimoire.Soundness.branchOneDead MojoGrimoire.Soundness.branchOtherDead MojoGrimoire.Soundness.CheckedScalarStmt.events MojoGrimoire.Soundness.checkedBranchStmt (fingerprint := "8089464926627968248")
A valid sequence determines its runtime frame and the assignments it may make to existing variables. Both alternatives of a conditional must be valid, and its condition avoids the function's list variables. Their common initialization facts suffice to execute either selected arm. An arm that cannot finish normally takes no part in the join, and the conditional can finish only if one of its arms can.
:::

:::readable MojoGrimoire.Soundness.checkedStmtRun MojoGrimoire.Soundness.checkedBlockRun MojoGrimoire.Soundness.checkedScopeRun (fingerprint := "16219670421662690039")
In a program of the fragment of list locals, in a function with scalar parameters, no origin and given list variables, from a scope of the function, each statement of the fragment none of whose calls runs code of a struct, a list declaration, a call and a `return` included, supplies the validation state for the remainder of its sequence, in either phase of validation, whether or not it is reachable. The remainder is reachable exactly when the sequence before it can finish normally. Leaving a nested scope discards its local declarations while retaining assignments to outer cells. A loop body may begin in different states on its first and later iterations.
:::
