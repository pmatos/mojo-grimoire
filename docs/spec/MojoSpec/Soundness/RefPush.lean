import VersoManual
import MojoGrimoire.Soundness.RefPush
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding a reference keeps the frame" =>

:::moduleDocs
:::

The statement `ref r = y` binds `r` where `y` is: at the variable `y` itself when `y` is no reference, or at the variable that `y` points into when `y` is a reference into one whole variable. A chain of references thus ends at a variable that is no reference, and of the type of each reference in the chain. The binding writes no cell and allocates none, so the frame keeps every fact it held, and gains one reference whose origin is in scope.

:::readable MojoGrimoire.Soundness.VarShape
*Definition: the shape of a variable that a reference may name.* A variable has this shape when it is no reference, or when it is a reference whose only origin is a whole variable and which may point into no temporary.
:::

:::readable MojoGrimoire.Soundness.VarShape.resolve MojoGrimoire.Soundness.VarShape.notTemp
A variable of this shape may be only one place: itself, or the variable its origin names. It may point into no temporary.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.refOrigin
In a frame, a variable of this shape is bound, and what its binding points at lies at the variable it resolves to. That variable is in scope, is no reference, and has the type of the variable of this shape.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.pushRef
*Theorem: a new reference keeps the frame.* Let `z` be a variable in scope that is no reference, and let the binding of `y` point at what lies at `z`. Then adding a fresh reference of the type of `z` whose only origin is `z`, bound where the binding of `y` points and owning nothing, keeps the frame with the same store.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.refVar
*Theorem: running a `ref` binding to a variable.* Let `x` be a fresh name of the type of `y`, and `y` a variable in scope of this shape. Then `ref x = y` runs whether or not `y` holds a value. It adds `x` in front of the variables, as a reference into the place that `y` may be, and it changes no cell.
:::

```pins
MojoGrimoire.Soundness.VarShape 1224001722363333335

MojoGrimoire.Soundness.VarShape.resolve 10037279799704883441

MojoGrimoire.Soundness.VarShape.notTemp 3155372218690390428

MojoGrimoire.Soundness.ScalarFrame.refOrigin 9443108629662707573

MojoGrimoire.Soundness.ScalarFrame.pushRef 8116606084662379640

MojoGrimoire.Soundness.RunsStmt.refVar 1947053194390457768
```
