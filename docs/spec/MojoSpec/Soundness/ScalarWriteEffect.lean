import VersoManual
import MojoGrimoire.Soundness.ScalarWriteEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Filling an owned scalar cell" =>

:::moduleDocs (fingerprint := "12416054424914584741")
:::

A whole-variable assignment fills one scalar cell, of an owned variable or a `mut` parameter, and leaves the facts for other variables untouched.

:::readable MojoGrimoire.Soundness.ScalarChanges.other MojoGrimoire.Soundness.ScalarChanges.assign (fingerprint := "12909033321460485946")
Assignment fills the unique binding with its target name. Any other outer variable keeps its previous initialization facts, including variables after the target in the same scope.
:::

:::readable MojoGrimoire.Soundness.filledScalarCell (fingerprint := "11203716382993766044")
A value of the destination’s declared scalar type satisfies the cell description after assignment to a scalar variable.
:::
