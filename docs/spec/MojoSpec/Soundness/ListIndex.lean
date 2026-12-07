import VersoManual
import MojoGrimoire.Soundness.ListIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locating an element of a list" =>

:::moduleDocs (fingerprint := "13528342469707976791")
:::

An element `xs[i]` is located in order: the variable, then the index, then the list in the variable's cell, whose length bounds the index. An index out of bounds ends the program with an error, which soundness permits.

:::readable MojoGrimoire.Soundness.Overwrites.list (fingerprint := "6317344712176965161")
A cell that holds a list still holds it once scalars of the store are overwritten.
:::

:::readable MojoGrimoire.Soundness.positionRuns (fingerprint := "10255763604027190259")
The position that an index names in a list is below the list's length. Finding it changes nothing, and may stop at an index out of bounds.
:::

:::readable MojoGrimoire.Soundness.elemRef (fingerprint := "17375166760956352821")
Locating an element of a variable that holds a list of scalars, whose index evaluates to an `Int` at every smaller fuel, gives a reference to a part of a cell that holds a scalar of the elements' type, or runs out of fuel or stack, or stops at an index out of bounds. Only the index can overwrite a cell.
:::
