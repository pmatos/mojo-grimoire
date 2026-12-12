import VersoManual
import MojoGrimoire.Soundness.ScalarParamState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding scalar and struct parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.paramState_scalar MojoGrimoire.Soundness.paramState_struct MojoGrimoire.Soundness.funStart_names
A scalar parameter starts initialized, with its declared name and type. A `var` parameter is owned, a `read` parameter is read-only and a `mut` parameter is mutable. A borrowed struct parameter starts read-only. Validation lists these parameters in reverse order.
:::

:::readable MojoGrimoire.Soundness.ParamCells.names MojoGrimoire.Soundness.ParamCells.frame
Bindings have the names of the parameters in declaration order. In a program without destructors, bindings for scalar and borrowed struct parameters with distinct names agree with the variables at entry to the body. None is a local reference. Two bindings may overlap only when both parameters are read-only.
:::

```pins
MojoGrimoire.Soundness.paramState_scalar 14135784897806484185

MojoGrimoire.Soundness.paramState_struct 5375769773199543500

MojoGrimoire.Soundness.funStart_names 16430949722267573381

MojoGrimoire.Soundness.ParamCells.names 16159785468114447431

MojoGrimoire.Soundness.ParamCells.frame 3116907419659680342
```
