import VersoManual
import MojoGrimoire.Soundness.RefDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validated reference bindings run" =>

:::moduleDocs
:::

In the shared grammar a function may bind a reference with `ref r = y`. Here `r` is one of the names of its references, and `y` is a variable in scope that is neither a list variable nor a struct parameter. So `y` is a scalar local, a scalar parameter or a reference bound earlier. Validation adds `r` as a reference into the variable that `y` resolves to, and execution binds `r` there.

:::readable MojoGrimoire.Soundness.LocalVars.scalarTy
A variable that names neither a list variable nor a struct parameter has type `Int` or `Bool`, whether or not it is a reference.
:::

:::readable MojoGrimoire.Soundness.refVar_check
*Theorem: what validation of a `ref` binding to a variable does.* Let the variable `y` be one whose binding may point into no temporary. When validation accepts `ref x = y`, then `y` is in scope and `x` is fresh. Validation adds one variable named `x`, of the type of `y`, with no part recorded as moved or uninitialized. It is a reference whose origins are the places that `y` may be, and it may point into no temporary. Nothing else changes.
:::

:::readable MojoGrimoire.Soundness.refVar_mutable
An accepted `ref` binding to a variable `y` adds a reference that may be changed through exactly when `y` may.
:::

:::readable MojoGrimoire.Soundness.checkedRefDeclStmt
*Theorem: a validated `ref` binding runs.* An accepted `ref` binding of the grammar runs in its frame. It binds a fresh reference in front of the frame, writes no variable, and keeps the frame of the function's variables, the phase and which checks are on.
:::

```pins
MojoGrimoire.Soundness.LocalVars.scalarTy 12949161398020232287

MojoGrimoire.Soundness.refVar_check 11585015850125578894

MojoGrimoire.Soundness.refVar_mutable 1241175566359964525

MojoGrimoire.Soundness.checkedRefDeclStmt 12411044083198298732
```
