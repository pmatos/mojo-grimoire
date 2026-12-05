import VersoManual
import MojoGrimoire.Soundness.ScalarOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands and delayed reads" =>

:::moduleDocs (fingerprint := "13558838674525376819")
:::

A scalar operand may retain a reference to a cell until its value is needed. An operand may call a function, which only adds cells to the store, so an operand located before a later one is evaluated still holds its value when the operation loads it.

:::readable MojoGrimoire.Soundness.OperandAt MojoGrimoire.Soundness.OperandAt.rank MojoGrimoire.Soundness.OperandAt.extend (fingerprint := "13895998981775976621")
A scalar operand is either a value of its type or a reference to a cell that holds a complete scalar of its type. Both kinds load at the usual operand rank, and both keep their meaning in every store that extends their own.
:::

:::readable MojoGrimoire.Soundness.readSlot MojoGrimoire.Soundness.readRoot MojoGrimoire.Soundness.OperandAt.load (fingerprint := "17202983823234855939")
A reference to a complete scalar can be read at every depth. Loading either form of operand gives a value of its type at every fuel level where evaluation succeeds, and changes nothing.
:::

:::readable MojoGrimoire.Soundness.readVariableRef MojoGrimoire.Soundness.Gives.exec (fingerprint := "5086134472524738502")
A variable denotes its innermost matching binding. A step that only reads keeps every cell of the store.
:::

:::readable MojoGrimoire.Soundness.ScalarEvaluation (fingerprint := "9804165163582961248")
*Definition: the evaluations of an expression.* The same scalar expression can supply a value, an operand or a result. Each is of the expression's type and keeps every cell of the store it starts from; an operand that refers to a cell finds it in the store it leaves.
:::
