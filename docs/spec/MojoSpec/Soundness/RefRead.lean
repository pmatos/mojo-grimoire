import VersoManual
import MojoGrimoire.Soundness.RefRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading through a reference in the frame" =>

:::moduleDocs
:::

A reference to an `Int` or a `Bool` whose only origin is a whole variable `y` is bound where the binding of `y` points, and `y` has a cell of the type of the reference. Where `y` is initialized, reading the reference gives the scalar in the cell of `y`, its operand is the place of `y`, and nothing changes. A later operand may change the cell of `y` before the reference is read; the read then gives the cell as it is then.

:::readable MojoGrimoire.Soundness.refVarRuns
*Theorem: reading through a reference in the frame.* Let a reference to an `Int` or a `Bool` have the whole variable `y` as its only origin, and let `y` be initialized. Then from every store where the frame holds, reading the reference gives the scalar in the cell of `y` as its value, its operand is the place of `y`, and neither changes the store.
:::

```pins
MojoGrimoire.Soundness.refVarRuns 8171980943377275915
```
