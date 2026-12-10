import VersoManual
import MojoGrimoire.Soundness.RefRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading through a reference in the frame" =>

:::moduleDocs
:::

A reference to an `Int` or a `Bool` whose only origin is a whole variable `y` is bound where the binding of `y` points. The variable `y` is in scope, is no reference, and has the type of the reference, so it has a cell of that type. Where `y` is initialized, reading the reference gives the scalar in the cell of `y`, its operand is the place of `y`, and nothing changes. An operand is read only once the operands after it are evaluated, so a later operand that changes the cell of `y` is seen by the read.

:::readable MojoGrimoire.Soundness.ScalarFrame.refRoot
In a frame, a reference whose only origin is a whole variable `y`, and which may point into no temporary, is bound at the reference of `y`. The variable `y` is in scope, is no reference, and has the type of the reference.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.refCell
In a frame, such a reference to an `Int` or a `Bool` has a binding that owns nothing, at the root of the cell of `y`. Where `y` is initialized, that cell holds a scalar of the type of the reference.
:::

:::readable MojoGrimoire.Soundness.refVarRuns
*Theorem: reading through a reference in the frame.* Let a reference to an `Int` or a `Bool` have the whole variable `y` as its only origin, and let `y` be initialized. Then from every store where the frame holds, reading the reference gives the scalar in the cell of `y` as its value, its operand is the place of `y`, and neither changes the store.
:::

```pins
MojoGrimoire.Soundness.ScalarFrame.refRoot 3443613227997353743

MojoGrimoire.Soundness.ScalarFrame.refCell 13957899440874670199

MojoGrimoire.Soundness.refVarRuns 8171980943377275915
```
