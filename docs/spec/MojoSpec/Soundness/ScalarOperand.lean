import VersoManual
import MojoGrimoire.Soundness.ScalarOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands and delayed reads" =>

:::moduleDocs (fingerprint := "6262526040886449659")
:::

A scalar operand may retain a reference to a cell until its value is needed. An operand may call a function, which adds cells to the store and may overwrite the scalar of a variable passed `mut` with another of the same type, so an operand located before a later one is evaluated still holds a value of its type when the operation loads it. Dropping nothing, and destroying a complete scalar, change nothing.

:::readable MojoGrimoire.Soundness.OperandAt MojoGrimoire.Soundness.OperandAt.rank MojoGrimoire.Soundness.OperandAt.overwrite (fingerprint := "2287757813575964359")
A scalar operand is either a value of its type or a reference to a cell that holds a complete scalar of its type. Both kinds load at the usual operand rank, and both keep their type in every store that overwrites their own.
:::

:::readable MojoGrimoire.Soundness.readSlot MojoGrimoire.Soundness.readRoot MojoGrimoire.Soundness.OperandAt.load (fingerprint := "6282957508047566822")
A reference to a complete scalar can be read at every depth, with or without the elements of a list. Loading either form of operand gives a value of its type at every fuel level where evaluation succeeds, and changes nothing.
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
