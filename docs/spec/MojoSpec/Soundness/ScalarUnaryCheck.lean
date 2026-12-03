import VersoManual
import MojoGrimoire.Soundness.ScalarUnaryCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variable reads and unary operator types" =>

:::moduleDocs (fingerprint := "4682666082714264844")
:::

In a scope of owned integers and Booleans, a variable read supplies the variable’s declared type. Applying a unary operator then requires a valid operand type for that operator.

:::readable MojoGrimoire.Soundness.scalarVariableReads (fingerprint := "14751818479033005309")
A valid read of an owned scalar variable uses its first binding in scope and requires an initialized value. Reading it by value or by reference preserves every local binding.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.unaryTyOfMethod MojoGrimoire.Soundness.scalarUnaryReads (fingerprint := "6343555102016837366")
A valid unary expression has the result type specified by the built-in rule for its operator and operand type. Operand mismatches and invalid constant tests can reject an expression before it acquires a result type.
:::
