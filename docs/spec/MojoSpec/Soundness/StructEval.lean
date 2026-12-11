import VersoManual
import MojoGrimoire.Soundness.StructEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running field reads and constructions" =>

:::moduleDocs
:::

A field read of a struct parameter reads, with no change, the field of the whole value in the parameter's cell that its path leads to: an `Int` or a `Bool`. A construction evaluates its arguments in order, each to a value of its field's type, and builds a whole value of its struct. A typed expression of the fragment runs to a value of its type.

:::readable MojoGrimoire.Soundness.fieldRuns
A field read starts at the part of a cell to which the variable is bound. It follows the fields from there, yielding a scalar of the expected type without changing the store.
:::

:::readable MojoGrimoire.Soundness.FieldOperand
A field read as an operand is located in the cell of its variable, at its path, and reads a scalar value of its type there.
:::

:::readable MojoGrimoire.Soundness.constructRuns
A construction whose arguments run to values of their fields' types runs to a whole value of its struct.
:::

```pins
MojoGrimoire.Soundness.fieldRuns 18242860325515651189

MojoGrimoire.Soundness.FieldOperand 18383506234126247960

MojoGrimoire.Soundness.constructRuns 15008786923010029310
```
