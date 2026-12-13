import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs
:::

A frame relates each variable in scope to a binding and to the initialization of the corresponding part of the store. A scalar or list local is bound at the root of a cell. A struct parameter can be bound to a field. With mutable field arguments enabled a mutable scalar parameter can also name a field. Two variables of different names may overlap only if both are `read` parameters, except for references bound with `ref`, which have no cell of their own. Bindings and variables match by name because their orders may differ.

:::readable MojoGrimoire.Soundness.ExtraBinding
During construction, the receiver occupies a cell of its own. Each initialized path in that cell holds a whole value of the declared type. In an ordinary frame the extra bindings are references.
:::

:::readable MojoGrimoire.Soundness.ScalarFrameAt MojoGrimoire.Soundness.ScalarFrame
In a frame, variables and bindings have the same names without repetition. An owned, `read` or `mut` variable names a part of an allocated cell whose contents agree with the variable. Except for the receiver under construction, every other variable is a reference. Unless a reference may point into a temporary, its binding lies at one of its origins. Each origin starts at an earlier variable that is itself free of reference bindings. No struct of the program declares a destructor.
:::

:::readable MojoGrimoire.Soundness.ScalarFrameAt.envDistinct MojoGrimoire.Soundness.ScalarFrameAt.apart_root MojoGrimoire.Soundness.ScalarFrameAt.lookupAny MojoGrimoire.Soundness.ScalarFrame.lookupLocal MojoGrimoire.Soundness.ScalarFrame.lookup MojoGrimoire.Soundness.ScalarFrame.lookupList
Each name has a unique binding. If a writable variable at the root of a cell shares that cell with a different variable, the latter must be a reference. Looking up an owned, `read` or `mut` variable finds its part of the cell. Without mutable field arguments this is the root for every scalar and list variable. An initialized list variable holds a list of complete scalars there.
:::

:::readable MojoGrimoire.Soundness.ScalarFrameAt.overwrite MojoGrimoire.Soundness.ScalarFrameAt.push MojoGrimoire.Soundness.ScalarFrameAt.declare
In a valid program an overwrite preserves the frame. A scalar cell keeps its type. In a struct cell every initialized path used by the frame still holds a whole value of its type, even in a receiver under construction. Without permission to change fields the same rule needs no validity assumption. Allocating a new cell preserves all earlier cells, so the frame can bind a fresh name to the new cell, apart from every other.
:::

:::readable MojoGrimoire.Soundness.ScalarFrameAt.exit
When a nested scope ends, dropping its leading variables and its new bindings preserves the frame of the outer scope, provided the remaining variables have the names of the outer variables, which name the outer bindings. Each reference that remains and may not point into a temporary keeps its place at one of its origins, since its origins are older than it and remain too.
:::

:::readable MojoGrimoire.Soundness.ScalarRuns MojoGrimoire.Soundness.StructRuns MojoGrimoire.Soundness.TypedRuns
*Definition: an expression that runs.* For both ordinary frames and those with a receiver under construction, an expression runs at a type when, at every fuel at which every function is safe to call with less fuel and from every store that agrees with the frame, its value, its operand and its result are of that type and overwrite the store for the variables of the frame. An expression of a struct type runs when, under the same conditions, its result and its operand are a whole value of the type and overwrite the store so. A typed expression runs when it does so at its type, a value type or a struct type.
:::

```pins
MojoGrimoire.Soundness.ScalarFrame 9868221972797477337

MojoGrimoire.Soundness.ScalarFrameAt.envDistinct 4395087308397402234

MojoGrimoire.Soundness.ScalarFrameAt.apart_root 8607124548374335235

MojoGrimoire.Soundness.ScalarFrameAt.lookupAny 10137423997547752635

MojoGrimoire.Soundness.ScalarFrame.lookupLocal 7642646456866168376

MojoGrimoire.Soundness.ScalarFrame.lookup 5776007277459400307

MojoGrimoire.Soundness.ScalarFrame.lookupList 11244041046637118769

MojoGrimoire.Soundness.ScalarFrameAt.overwrite 2412761348206605422

MojoGrimoire.Soundness.ScalarFrameAt.push 14224360836579641556

MojoGrimoire.Soundness.ScalarFrameAt.declare 10864576585184252564

MojoGrimoire.Soundness.ScalarFrameAt.exit 11600113096365465755

MojoGrimoire.Soundness.ScalarRuns 14971444509215506427

MojoGrimoire.Soundness.StructRuns 418575369278799324

MojoGrimoire.Soundness.TypedRuns 7595476364899148757

MojoGrimoire.Soundness.ExtraBinding 3325879154375522950

MojoGrimoire.Soundness.ScalarFrameAt 6294331219291127045
```
