import VersoManual
import MojoGrimoire.Soundness.RefAssignEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A write through a reference starts from a value" =>

:::moduleDocs
:::

An assignment `r = e`, where `r` is bound with `ref` to a variable `y`, reads `y` before it evaluates `e`. So `y` must hold a value when the assignment starts, not only once `e` is validated. When validating `e` only reads the state, the state it leaves differs from the one the assignment starts from only in the changes it records, so `y`, initialized in the first, is initialized in the second.

:::readable MojoGrimoire.Soundness.refAssign_entry
*Theorem: the referent holds a value on entry.* Let `r` be bound with `ref` to the variable `y`, and let every reference in scope point into whole variables. Let `e` be validated as a value, and be neither a list literal of an unknown element type nor a bracket literal of type `Int` whose length is not one. Let validating `e` establish a property of its type, which no type that converts to the type of `r` as a function type does has, and let validating `e`, and, given that property of the type of `r`, the construction it may need, change nothing but the changes they record. Then a valid assignment `r = e` changes nothing but the changes it records, the property holds of the declared type of `r`, and, where ownership is validated, `y` is initialized when the assignment starts.
:::

```pins
MojoGrimoire.Soundness.refAssign_entry 7372482627983557899
```
