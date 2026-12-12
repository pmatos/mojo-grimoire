import VersoManual
import MojoGrimoire.Soundness.ScalarWhileCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar while loops" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.CheckedScalarScope MojoGrimoire.Soundness.CheckedScalarScope.runs
The body of a loop removes its own locals. Its outer bindings retain the effects of assignments, satisfy the runtime frame, and preserve the phase and mode of validation. The code after it is reachable exactly when the code before it was and the body can finish normally.
:::

:::readable MojoGrimoire.Soundness.Strict.taking MojoGrimoire.Soundness.checkedLoopExit MojoGrimoire.Soundness.checkedWhileStmt
An edge selected at run time preserves strict validation. Only a false test reaches the code following a loop without breaks. A valid loop whose condition is an expression of the fragment of struct parameters and uses list variables and references only where the fragment allows has a Boolean condition and a body valid from the incoming scope whenever the test can succeed. A body that cannot finish normally runs at most once, and the validation state after the loop is the one after its condition. If validation repeats from a joined head, the second pass establishes the facts for later iterations. If it skips that pass, the loop-head comparison identifies the same outer bindings. The guarantees for the nested body therefore extend to the entire loop at every budget at which every function is safe to call with less fuel.
:::

```pins
MojoGrimoire.Soundness.CheckedScalarScope 11108027874356620145

MojoGrimoire.Soundness.CheckedScalarScope.runs 1753665556890973772

MojoGrimoire.Soundness.checkedWhileStmt 2604236843707287970

MojoGrimoire.Soundness.Strict.taking 5827734103170958193

MojoGrimoire.Soundness.checkedLoopExit 4797579597984642796
```
