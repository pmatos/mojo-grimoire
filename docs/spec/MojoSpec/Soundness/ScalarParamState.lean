import VersoManual
import MojoGrimoire.Soundness.ScalarParamState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding scalar, list and struct parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.paramState_ordinary MojoGrimoire.Soundness.paramState_scalar MojoGrimoire.Soundness.paramState_struct MojoGrimoire.Soundness.funStart_names
An ordinary parameter starts initialized, with its declared name and type. A `var` parameter is owned, a `read` parameter is read-only and a `mut` parameter is mutable. A struct passed by `read` starts read-only. Validation lists these parameters in reverse order.
:::

:::readable MojoGrimoire.Soundness.ParamCellsAt.names MojoGrimoire.Soundness.ParamCellsAt.frameOf MojoGrimoire.Soundness.ParamCells.frame
Bindings have the names of the parameters in declaration order. In a program without destructors, ordinary parameters with distinct names agree with the variables at body entry when struct parameters are borrowed. A list is at the root of its cell. A read-only parameter can borrow a struct at any path. With mutable field arguments enabled the frame also admits mutable structs and mutable scalar fields. The rule specializes to signatures with only scalars and read-only structs. None is a local reference. Two bindings may overlap only when both parameters are read-only.
:::

```pins
MojoGrimoire.Soundness.ParamCellsAt.frameOf 5382657416804876140

MojoGrimoire.Soundness.paramState_ordinary 14402656669269732928

MojoGrimoire.Soundness.paramState_scalar 14135784897806484185

MojoGrimoire.Soundness.paramState_struct 5375769773199543500

MojoGrimoire.Soundness.funStart_names 16430949722267573381

MojoGrimoire.Soundness.ParamCellsAt.names 4878401904746581691

MojoGrimoire.Soundness.ParamCells.frame 3116907419659680342
```
