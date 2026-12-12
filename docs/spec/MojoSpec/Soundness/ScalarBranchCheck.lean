import VersoManual
import MojoGrimoire.Soundness.ScalarBranchCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reachable scalar branches" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.keptBranch MojoGrimoire.Soundness.branchOneDead MojoGrimoire.Soundness.branchOtherDead
A branch contributes assignments to the continuation only if its condition can select it and the arm can reach its end. If either arm cannot do so, the other supplies the entire outgoing frame.
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt.events MojoGrimoire.Soundness.checkedBranchStmt
Each possible arm runs from the bindings left by the condition. When both can finish, their joined frame supports either execution. An impossible arm requires no execution guarantee. Recording events and exits of enclosing loops leaves these guarantees intact.
:::

```pins
MojoGrimoire.Soundness.keptBranch 4753965767166341170

MojoGrimoire.Soundness.branchOneDead 9091204859748510205

MojoGrimoire.Soundness.branchOtherDead 15323897023021261

MojoGrimoire.Soundness.CheckedScalarStmt.events 9743046725570601943

MojoGrimoire.Soundness.checkedBranchStmt 1337405498954663331
```
