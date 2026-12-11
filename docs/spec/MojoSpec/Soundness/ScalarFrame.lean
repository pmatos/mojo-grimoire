import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs
:::

A frame relates each variable in scope to a binding and to the initialization of the corresponding part of the store. A scalar or list variable is bound at the root of a cell. A struct parameter may also be bound to a field. Two variables of different names may overlap only if both are `read` parameters, except for references bound with `ref`, which have no cell of their own. Bindings and variables match by name because their orders may differ.

:::readable MojoGrimoire.Soundness.ScalarFrame
In a frame, variables and bindings have the same names without repetition. An owned, `read` or `mut` variable names a part of an allocated cell whose contents agree with the variable. Every other variable is a reference. Unless it may point into a temporary, its binding lies at one of its origins. Each origin starts at an earlier variable that is itself free of reference bindings. No struct of the program declares a destructor.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.envDistinct MojoGrimoire.Soundness.ScalarFrame.apart_root MojoGrimoire.Soundness.ScalarFrame.lookupAny MojoGrimoire.Soundness.ScalarFrame.lookupLocal MojoGrimoire.Soundness.ScalarFrame.lookup MojoGrimoire.Soundness.ScalarFrame.lookupList
Each name has a unique binding. If a writable variable at the root of a cell shares that cell with a different variable, the latter must be a reference. Looking up an owned, `read` or `mut` variable finds its part of the cell. For scalar and list variables this is the root. An initialized list variable holds a list of complete scalars there.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.overwrite MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare
An overwrite preserves a frame. A scalar cell may hold another scalar of the same type, and each part of a struct cell keeps its contents. Allocating a new cell preserves all earlier cells, so the frame can bind a fresh name to the new cell, apart from every other.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.exit
When a nested scope ends, dropping its leading variables and its new bindings preserves the frame of the outer scope, provided the remaining variables have the names of the outer variables, which name the outer bindings. Each reference that remains and may not point into a temporary keeps its place at one of its origins, since its origins are older than it and remain too.
:::

:::readable MojoGrimoire.Soundness.ScalarRuns MojoGrimoire.Soundness.StructRuns MojoGrimoire.Soundness.TypedRuns
*Definition: an expression that runs.* An expression runs at a type when, at every fuel at which every function is safe to call with less fuel and from every store that agrees with the frame, its value, its operand and its result are of that type and overwrite the store for the variables of the frame. An expression of a struct type runs when, under the same conditions, its result and its operand are a whole value of the type and overwrite the store so. A typed expression runs when it does so at its type, a value type or a struct type.
:::

```pins
MojoGrimoire.Soundness.ScalarFrame 12052177992642151401

MojoGrimoire.Soundness.ScalarFrame.envDistinct 7028682829596317326

MojoGrimoire.Soundness.ScalarFrame.apart_root 4090662961079857949

MojoGrimoire.Soundness.ScalarFrame.lookupAny 11226146007157809100

MojoGrimoire.Soundness.ScalarFrame.lookupLocal 9909643227099322424

MojoGrimoire.Soundness.ScalarFrame.lookup 2771168130324581390

MojoGrimoire.Soundness.ScalarFrame.lookupList 11797206072372438574

MojoGrimoire.Soundness.ScalarFrame.overwrite 14944507910903300204

MojoGrimoire.Soundness.ScalarFrame.push 8424565257173246996

MojoGrimoire.Soundness.ScalarFrame.declare 14338774369259254316

MojoGrimoire.Soundness.ScalarFrame.exit 16877799979113829343

MojoGrimoire.Soundness.ScalarRuns 334274425138124677

MojoGrimoire.Soundness.StructRuns 14402741224854844132

MojoGrimoire.Soundness.TypedRuns 7595476364899148757
```
