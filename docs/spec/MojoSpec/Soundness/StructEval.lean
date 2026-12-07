import VersoManual
import MojoGrimoire.Soundness.StructEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running field reads and constructions" =>

:::moduleDocs (fingerprint := "6545364608661288816")
:::

A field read of a struct parameter reads, with no change, the field of the whole value in the parameter's cell that its path leads to: an `Int` or a `Bool`. A construction evaluates its arguments in order, each to a value of its field's type, and builds a whole value of its struct. A typed expression of the fragment runs to a value of its type.

:::readable MojoGrimoire.Soundness.fieldRead_run MojoGrimoire.Soundness.fieldRuns (fingerprint := "4869328478435818506")
A field read runs with no change and gives the scalar value that the path of its fields leads to in the whole value of its variable, a value of its type.
:::

:::readable MojoGrimoire.Soundness.FieldOperand (fingerprint := "18383506234126247960")
A field read as an operand is located in the cell of its variable, at its path, and reads a scalar value of its type there.
:::

:::readable MojoGrimoire.Soundness.constructRuns (fingerprint := "15008786923010029310")
A construction whose arguments run to values of their fields' types runs to a whole value of its struct.
:::
