import VersoManual
import MojoGrimoire.Soundness.ScalarSimple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and executing simple scalar statements" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.CheckedScalarStmt MojoGrimoire.Soundness.CheckedScalarStmt.mode MojoGrimoire.Soundness.CheckedScalarStmt.ofScope
A valid scalar statement, in either phase of validation, whether or not it is reachable, keeps the phase and the mode of validation, and leaves the code after it reachable exactly when the code before it was and the statement can finish normally. Where ownership is validated, and every function is safe to call with less fuel, it can execute at any budget, subject to resource exhaustion and to an index out of bounds, finishing normally only if the code after it is reachable. When that code is reachable, its resulting scope agrees with the declared bindings and possible assignments.
:::

:::readable MojoGrimoire.Soundness.checkedDeclStmt MojoGrimoire.Soundness.checkedAssignStmt
Take statements whose expressions are expressions of the fragment of struct parameters. A declaration of a name other than `_` introduces a fresh ordinary local, named like no struct parameter and no reference, a scalar that is no list variable. An assignment fills the existing target, which no reference name names. In both cases the expression uses list variables and references only where the fragment allows, and the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedListDeclStmt
A declaration of a list variable, named neither `_` nor like a struct parameter or a reference, whose elements are such expressions that use list variables and references only where the fragment allows, introduces a fresh ordinary local that holds its list, and the store satisfies the type and initialization facts of the resulting frame.
:::

:::readable MojoGrimoire.Soundness.checkedPrintStmt MojoGrimoire.Soundness.checkedPassStmt
A print statement may interleave string literals and expressions that use list variables and references only where the fragment allows. Each expression has a printable scalar type. Each string literal supplies its own text. Printing and passing both preserve the existing local bindings.
:::

```pins
MojoGrimoire.Soundness.CheckedScalarStmt 11112730132595068724

MojoGrimoire.Soundness.CheckedScalarStmt.mode 11074364247145239130

MojoGrimoire.Soundness.CheckedScalarStmt.ofScope 8516284959295145425

MojoGrimoire.Soundness.checkedDeclStmt 16011872850143903237

MojoGrimoire.Soundness.checkedAssignStmt 9865943821157464607

MojoGrimoire.Soundness.checkedListDeclStmt 8940138942572898882

MojoGrimoire.Soundness.checkedPrintStmt 11426035014884744076

MojoGrimoire.Soundness.checkedPassStmt 4496784100085422123
```
