import VersoManual
import MojoGrimoire.Soundness.RefRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading through a reference in the frame" =>

:::moduleDocs
:::

A reference to an `Int` or a `Bool` whose only origin is a whole variable `y` is bound where the binding of `y` points, and that part of the cell has the type of the reference. A mutable parameter may name a field of an enclosing struct. Where `y` is initialized, reading the reference gives the scalar at the path of `y`, its operand is the place of `y`, and nothing changes. A later operand may change that part before the read takes place. The read gives the value at the time of the read.

:::readable MojoGrimoire.Soundness.refVarRuns
*Theorem: reading through a reference in the frame.* Let a reference to an `Int` or a `Bool` have the whole variable `y` as its only origin, and let `y` be initialized. Then from every store where the frame holds, reading the reference gives the scalar at the path of `y` as its value, its operand is the place of `y`, and neither changes the store.
:::

```pins
MojoGrimoire.Soundness.refVarRuns 6736496926016079272
```
