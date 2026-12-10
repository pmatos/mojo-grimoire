import VersoManual
import MojoGrimoire.Soundness.ScalarWriteEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Filling an owned scalar cell" =>

:::moduleDocs
:::

A whole-variable assignment fills one scalar cell, of an owned variable or a `mut` parameter, and leaves the facts for other variables untouched.

:::readable MojoGrimoire.Soundness.ScalarChanges.other MojoGrimoire.Soundness.ScalarChanges.assign
Assignment fills the unique binding with its target name. Any other outer variable keeps its previous initialization facts, including variables after the target in the same scope.
:::

:::readable MojoGrimoire.Soundness.filledScalarCell
A value of the destination’s declared scalar type satisfies the cell description after assignment to a scalar variable.
:::

```pins
MojoGrimoire.Soundness.ScalarChanges.other 4941694109005528040

MojoGrimoire.Soundness.ScalarChanges.assign 4421696741346964609

MojoGrimoire.Soundness.filledScalarCell 11203716382993766044
```
