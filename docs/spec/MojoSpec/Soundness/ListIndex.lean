import VersoManual
import MojoGrimoire.Soundness.ListIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locating an element of a list" =>

:::moduleDocs (fingerprint := "10032217007822963503")
:::

An element `xs[i]` is located in order: the variable, then the index, then the list in the variable's cell, whose length bounds the index. An index out of bounds ends the program with an error, which soundness permits.

:::readable MojoGrimoire.Soundness.Overwrites.list (fingerprint := "6317344712176965161")
A cell that holds a list still holds it once scalars of the store are overwritten.
:::

:::readable MojoGrimoire.Soundness.ScalarPart (fingerprint := "3635239498753716087")
*Definition: a scalar part.* A reference names a part of a cell that holds a scalar of a type.
:::

:::readable MojoGrimoire.Soundness.positionRuns (fingerprint := "7438980084131481766")
The position that an index names in a list of scalars holds a scalar of the elements' type. An index that is negative or not below the length is out of bounds. Nothing changes.
:::

:::readable MojoGrimoire.Soundness.elemRef (fingerprint := "8128051290847036020")
Locating an element of a variable that holds a list of scalars, whose index evaluates to an `Int` at every smaller fuel, gives a part that holds a scalar of the elements' type, or stops at an index out of bounds. Only the index can overwrite a cell.
:::
