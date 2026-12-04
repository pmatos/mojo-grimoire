import VersoManual
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar blocks and nested scopes" =>

:::moduleDocs (fingerprint := "3865373904448016407")
:::

The guarantees for a reachable scalar statement extend to sequences and nested lexical scopes.

:::readable MojoGrimoire.Soundness.CheckedScalarBlock MojoGrimoire.Soundness.checkedBranchStmt (fingerprint := "5464302641111085151")
A valid sequence determines its runtime frame and the assignments it may make to existing variables. Both alternatives of a conditional must be valid. Their common initialization facts suffice to execute either selected arm.
:::

:::readable MojoGrimoire.Soundness.checkedStmtRun MojoGrimoire.Soundness.checkedBlockRun MojoGrimoire.Soundness.checkedScopeRun (fingerprint := "14765289620339495567")
In a program of scalar functions, each statement, a call included, supplies the validation state for the remainder of its sequence. Leaving a nested scope discards its local declarations while retaining assignments to outer cells. A loop body may begin in different states on its first and later iterations.
:::
