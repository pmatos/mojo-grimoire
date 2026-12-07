import VersoManual
import MojoGrimoire.Soundness.ScalarOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands and delayed reads" =>

:::moduleDocs (fingerprint := "13440989786702667947")
:::

A scalar operand may retain a reference to a cell until its value is needed. An operand may call a function, which adds cells to the store and may overwrite the scalar of a variable passed `mut` with another of the same type, so an operand located before a later one is evaluated still holds a value of its type when the operation loads it. Dropping nothing, and destroying a complete scalar, change nothing.

:::readable MojoGrimoire.Soundness.OperandAt MojoGrimoire.Soundness.OperandAt.rank MojoGrimoire.Soundness.OperandAt.overwrite (fingerprint := "15172929016503072756")
A scalar operand is either a value of its type or a reference to a part of a cell, at a path of fields, that holds a complete scalar of its type: the root of a variable's cell, or a field of a struct parameter. Both kinds load at the usual operand rank, and both keep their type in every store that overwrites their own.
:::

:::readable MojoGrimoire.Soundness.inspectPart MojoGrimoire.Soundness.readPart (fingerprint := "7642592404369096782")
The part of a cell at a path is inspected with no change, and a complete scalar there is read with no change.
:::

:::readable MojoGrimoire.Soundness.readSlot MojoGrimoire.Soundness.readRoot (fingerprint := "13618919544525300048")
A reference to a complete scalar can be read at every depth, with or without the elements of a list, and the read changes nothing.
:::

:::readable MojoGrimoire.Soundness.readVariableRef MojoGrimoire.Soundness.Gives.exec (fingerprint := "17218820319930804288")
A variable denotes its innermost matching binding. A step that only reads keeps every cell of the store, so it overwrites it for any variables.
:::

:::readable MojoGrimoire.Soundness.ScalarEvaluation (fingerprint := "10475685987706600654")
*Definition: the evaluations of an expression.* The same scalar expression can supply a value, an operand or a result. Each is of the expression's type and overwrites the store it starts from for the variables; an operand that refers to a cell finds a scalar of its type there in the store it leaves.
:::

:::readable MojoGrimoire.Soundness.dropEmptyRead MojoGrimoire.Soundness.destroyScalar (fingerprint := "7311136348853413004")
An empty cleanup schedule and destruction of a complete scalar preserve the execution state. Each operation still charges its fuel and stack depth.
:::
