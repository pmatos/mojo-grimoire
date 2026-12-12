import VersoManual
import MojoGrimoire.Soundness.RefRoot
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where a reference points in the frame" =>

:::moduleDocs
:::

A reference to an `Int` or a `Bool` whose only origin is a whole variable `y` is bound where the binding of `y` points. The variable `y` is in scope, is no reference, and has the type of the reference; where the reference may be changed through, `y` may change too. So `y` has a cell of that type, which holds a scalar where `y` is initialized, and the reference is bound at the root of that cell. Reads and writes through a reference, and a reference passed to a `mut` parameter, rest on these facts.

:::readable MojoGrimoire.Soundness.At.var_ref
A reference that lies at a variable is that variable's own reference.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.refRoot
In a frame, a reference whose only origin is a whole variable `y`, and which may point into no temporary, is bound at the reference of `y`. The variable `y` is in scope, is no reference, and has the type of the reference.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.refCell
In a frame, such a reference to an `Int` or a `Bool` has a binding that owns nothing, at the root of the cell of `y`. Where `y` is initialized, that cell holds a scalar of the type of the reference.
:::

```pins
MojoGrimoire.Soundness.At.var_ref 13288420536716986865

MojoGrimoire.Soundness.ScalarFrame.refRoot 16161009871217026722

MojoGrimoire.Soundness.ScalarFrame.refCell 16470832892792063151
```
