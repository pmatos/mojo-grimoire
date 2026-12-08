import VersoManual
import MojoGrimoire.Soundness.ScalarUnaryCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variable reads and unary operator types" =>

:::moduleDocs (fingerprint := "12993607707001318315")
:::

A variable read supplies the variable’s declared type. Applying a unary operator then requires a valid operand type for that operator.

:::readable MojoGrimoire.Soundness.ScalarCheck.unaryTyOfMethod MojoGrimoire.Soundness.scalarUnaryReads (fingerprint := "13208647520322252579")
A valid unary expression whose operand is no test of a struct by its `__bool__` has the result type specified by the built-in rule for its operator and operand type; on a test, `not` gives the type of its result's `__invert__`. Operand mismatches and invalid constant tests can reject an expression before it acquires a result type.
:::
