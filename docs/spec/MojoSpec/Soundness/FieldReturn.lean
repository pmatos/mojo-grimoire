import VersoManual
import MojoGrimoire.Soundness.FieldReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The caller’s writable paths" =>

:::moduleDocs
:::

Consider passing `p.left` to a mutable parameter and `p.right` to a read-only one. Both arguments name the same cell. The function can change fields under `left` and must preserve the value under `right`.

:::readable MojoGrimoire.Soundness.parameterWrites MojoGrimoire.Soundness.fieldWrites MojoGrimoire.Soundness.writtenCells
Inside the function, each mutable parameter contributes the path of its binding. In the caller, a mutable argument contributes the path of its starting variable followed by the fields selected by the argument. This identifies both the cells that may change and the permitted paths within struct cells.
:::

:::readable MojoGrimoire.Soundness.BodyParam MojoGrimoire.Soundness.BodyParam.mode MojoGrimoire.Soundness.BodyParam.noOut
These parameters are read-only borrows or copies, mutable borrows, or owned scalar copies. None is an output parameter. An owned scalar has a fresh cell. A read-only struct temporary is already present at body entry. Neither grants permission to mutate a place in the caller.
:::

:::readable MojoGrimoire.Soundness.FieldOrigin.writable MojoGrimoire.Soundness.FieldBindings.writable MojoGrimoire.Soundness.FieldBindings.overwrites
Every mutable binding traces back to a mutable argument at the same path. A fresh copy cannot contribute such a binding. When the body respects these permissions and leaves complete values at borrowed parts, its effects on the original store stay within the caller's mutable arguments.
:::

```pins
MojoGrimoire.Soundness.parameterWrites 7201486450828433494

MojoGrimoire.Soundness.fieldWrites 4962879299173909373

MojoGrimoire.Soundness.writtenCells 10041979698811856484

MojoGrimoire.Soundness.FieldOrigin.writable 9040293801323216766

MojoGrimoire.Soundness.FieldBindings.writable 3574153217772018326

MojoGrimoire.Soundness.FieldBindings.overwrites 5700407674132885949

MojoGrimoire.Soundness.BodyParam 1117942295231783084

MojoGrimoire.Soundness.BodyParam.mode 8325746751849383390

MojoGrimoire.Soundness.BodyParam.noOut 4930903083491909484
```
