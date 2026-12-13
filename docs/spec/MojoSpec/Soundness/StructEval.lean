import VersoManual
import MojoGrimoire.Soundness.StructEval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running field reads and constructions" =>

:::moduleDocs
:::

A field read of a struct parameter reads, with no change, the field of the whole value in the parameter's cell that its path leads to: an `Int` or a `Bool`. Both forms of construction evaluate arguments in order and build a whole value of the struct. A typed expression of the fragment runs to a value of its type.

:::readable MojoGrimoire.Soundness.fieldSteps_path MojoGrimoire.Soundness.fieldRuns
A field read starts at the part of a cell to which the variable is bound, for both `read` and `mut` parameters. The steps it follows from there match the path used to determine initialization. It yields a scalar of the expected type without changing the store, even when a sibling field of the receiver is still blank.
:::

:::readable MojoGrimoire.Soundness.FieldOperand
Each argument of a fieldwise construction supplies either a scalar operand of its field’s type or a whole struct value of that type. A scalar operand can name a location whose value will be loaded after all arguments have been evaluated.
:::

:::readable MojoGrimoire.Soundness.structRuns_of_call
Both constructions yield their result directly as a value. Evaluating a construction as an operand uses that value immediately. The call itself runs with less fuel.
:::

:::readable MojoGrimoire.Soundness.initializerRuns
An explicit constructor calls the initializer with a fresh receiver. When the call succeeds, the receiver is whole. An enclosing call can use this value immediately or borrow it in a temporary. Mutable scalar arguments keep the changes made during construction.
:::

:::readable MojoGrimoire.Soundness.constructRuns
A fieldwise construction whose arguments run to values of their fields' types runs to a whole value of its struct.
:::

```pins
MojoGrimoire.Soundness.fieldRuns 2012651219642444528

MojoGrimoire.Soundness.FieldOperand 18383506234126247960

MojoGrimoire.Soundness.constructRuns 3902262988365513655

MojoGrimoire.Soundness.fieldSteps_path 11989200095988395508

MojoGrimoire.Soundness.initializerRuns 9396202007279306880

MojoGrimoire.Soundness.structRuns_of_call 10537665082065482071
```
