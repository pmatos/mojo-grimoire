import VersoManual
import MojoGrimoire.Soundness.ScalarOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands and delayed reads" =>

:::moduleDocs (fingerprint := "6160093196169065165")
:::

:::readable MojoGrimoire.Soundness.OperandAt MojoGrimoire.Soundness.ResultAt MojoGrimoire.Soundness.OperandAt.rank (fingerprint := "1503876821837661331")
A scalar operand is either its value or a reference to a complete slot of its type. Both kinds load at the usual operand rank. A scalar result contains its value.
:::

:::readable MojoGrimoire.Soundness.readSlot MojoGrimoire.Soundness.OperandAt.load (fingerprint := "18272601420129294784")
A reference to a complete scalar can be read at every depth. Loading either form of operand gives a scalar of its type at every fuel level where evaluation succeeds.
:::

:::readable MojoGrimoire.Soundness.readVariableRef MojoGrimoire.Soundness.typedVariableSlot (fingerprint := "13563917392033502952")
Variable lookup uses the first matching binding. When the checker marks its live scalar as definitely initialized, the binding designates a complete scalar in the store.
:::

:::readable MojoGrimoire.Soundness.ScalarEvaluation MojoGrimoire.Soundness.ScalarEvaluation.ofValue (fingerprint := "16684980189862957257")
The evaluator can be asked for a value, an operand or a result. Knowing how the value evaluates at every fuel also describes the two delayed forms. A plain variable used as an operand keeps its actual reference.
:::
