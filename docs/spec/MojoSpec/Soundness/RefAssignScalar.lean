import VersoManual
import MojoGrimoire.Soundness.RefAssignScalar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A write through a reference from a scalar expression" =>

:::moduleDocs
:::

A write `r = e` through a reference starts from a value when validation can be shown to only read the state while it checks `e`. For a scalar expression of the shared grammar this holds in any frame of the fragment, with references in scope, whose origins are whole variables, even when the expression reads through a reference, as in `r = r + 1`.

:::readable MojoGrimoire.Soundness.refAssign_scalar
*Theorem: a write from a scalar expression starts from a value.* Let `r` be a reference into the variable `y`, and `e` a scalar expression of the grammar that uses list variables and references only where the fragment allows, in a frame of the fragment. When validation accepts `r = e`, it records changes only and types `e` at the declared type of `r`. Where ownership is validated, it finds `y` initialized in the state it starts from.
:::

```pins
MojoGrimoire.Soundness.refAssign_scalar 14784844212614829702
```
