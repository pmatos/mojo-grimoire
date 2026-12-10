import VersoManual
import MojoGrimoire.Soundness.RefAssignEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A write through a reference starts from a value" =>

:::moduleDocs (fingerprint := "14997096979396591540")
:::

An assignment `r = e`, where `r` is bound with `ref` to a variable `y`, reads `y` before it evaluates `e`. So `y` must hold a value when the assignment starts, not only once `e` is validated. When validating `e` only reads the variables, the variables it leaves are those the assignment starts from, so `y`, initialized in the first, is initialized in the second. A value that changes a variable, such as a call that is passed `y` `mut`, falls outside this.

:::readable MojoGrimoire.Soundness.refAssign_entry (fingerprint := "14997096979396591540")
*Theorem: the referent holds a value on entry.* Let `r` be bound with `ref` to the variable `y`, and let every reference in scope point into whole variables. Let `e` be validated as a value, and be neither a list literal of an unknown element type nor a bracket literal of type `Int` whose length is not one. Let validating `e`, and the construction it may need, only read the state: they change no variable. Then a valid assignment `r = e` leaves the variables as they were, and, where ownership is validated, `y` is initialized when the assignment starts.
:::
