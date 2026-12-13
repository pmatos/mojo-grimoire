import VersoManual
import MojoGrimoire.Soundness.ScalarOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands and delayed reads" =>

:::moduleDocs
:::

A scalar operand may retain a reference to a cell until its value is needed. An operand may call a function, which adds cells to the store and may overwrite the scalar of a variable passed `mut` with another of the same type, so an operand located before a later one is evaluated still holds a value of its type when the operation loads it. Dropping nothing, and destroying a complete scalar, change nothing.

:::readable MojoGrimoire.Soundness.OperandAt MojoGrimoire.Soundness.OperandAt.rank MojoGrimoire.Soundness.OperandAt.overwrite
A scalar operand is either a value of its type or a reference to a complete scalar of its type in a cell. It can name a scalar variable, a field of a struct parameter, or an element of a list variable. Both kinds load at the usual operand rank and keep their type across overwrites. Even a field located before a later write still holds a scalar of the expected type at the time of the read.
:::

:::readable MojoGrimoire.Soundness.inspectPart MojoGrimoire.Soundness.readPart
The part of a cell at a path is inspected with no change, and a complete scalar there is read with no change.
:::

:::readable MojoGrimoire.Soundness.readSlot MojoGrimoire.Soundness.readRoot
A reference to a complete scalar can be read at every depth, with or without the elements of a list, and the read changes nothing.
:::

:::readable MojoGrimoire.Soundness.readVariableRef MojoGrimoire.Soundness.Gives.exec
A variable denotes its innermost matching binding. A step that only reads keeps every cell of the store, so it overwrites it for any variables.
:::

:::readable MojoGrimoire.Soundness.ScalarEvaluationAt MojoGrimoire.Soundness.ScalarEvaluation
*Definition: the evaluations of an expression.* The same scalar expression can supply a value, an operand or a result. Each has the expression's type and respects the same permissions for writes to fields. In the case of mutable scalar roots alone there are no field permissions. A located operand still finds a scalar of its type in the store it leaves.
:::

:::readable MojoGrimoire.Soundness.dropEmptyRead MojoGrimoire.Soundness.destroyScalar
An empty cleanup schedule and destruction of a complete scalar preserve the execution state. Each operation still charges its fuel and stack depth.
:::

:::readable MojoGrimoire.Soundness.readListRoot
The root of a cell that holds a list can be read without its elements, at every depth, without changing the machine.
:::

```pins
MojoGrimoire.Soundness.readListRoot 3459433651631637544

MojoGrimoire.Soundness.OperandAt 2188324193946420059

MojoGrimoire.Soundness.OperandAt.rank 1294329931811274032

MojoGrimoire.Soundness.OperandAt.overwrite 4238099316424517579

MojoGrimoire.Soundness.inspectPart 15926394439439403976

MojoGrimoire.Soundness.readPart 13569568894983127245

MojoGrimoire.Soundness.readSlot 5753083347791772467

MojoGrimoire.Soundness.readRoot 4319328057632319476

MojoGrimoire.Soundness.readVariableRef 1434967738086416231

MojoGrimoire.Soundness.Gives.exec 2847028376873230287

MojoGrimoire.Soundness.ScalarEvaluation 11068098949760231310

MojoGrimoire.Soundness.dropEmptyRead 13208801126784753094

MojoGrimoire.Soundness.destroyScalar 1217742531426828897

MojoGrimoire.Soundness.ScalarEvaluationAt 9844608302065394447
```
