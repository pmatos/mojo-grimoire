import VersoManual
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar blocks and nested scopes" =>

:::moduleDocs (fingerprint := "16871088353795794894")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarBlock MojoGrimoire.Soundness.checkedBranchStmt (fingerprint := "5464302641111085151")
A checked sequence carries its runtime frame and the assignments it may make to existing variables. A branch checks both alternatives and reconciles their scalar facts so the selected arm can execute.
:::

:::readable MojoGrimoire.Soundness.checkedStmtRun MojoGrimoire.Soundness.checkedBlockRun MojoGrimoire.Soundness.checkedScopeRun (fingerprint := "17831648833760785190")
The statement, sequence and scope proofs follow the source syntax together. The proof of a sequence passes each successful checker state to its tail. A nested scope discards its local declarations, retaining every assignment to its enclosing cells. The loop case may reuse its body proof at different checker states.
:::
