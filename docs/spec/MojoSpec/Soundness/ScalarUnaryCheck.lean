import VersoManual
import MojoGrimoire.Soundness.ScalarUnaryCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variable reads and unary operator types" =>

:::moduleDocs (fingerprint := "16107082700619872621")
:::

A variable read supplies the variable’s declared type. Applying a unary operator then requires a valid operand type for that operator.

:::readable MojoGrimoire.Soundness.ScalarCheck.unaryTyOfMethod MojoGrimoire.Soundness.scalarUnaryReads (fingerprint := "5802040382102624869")
A valid unary expression has the result type specified by the built-in rule for its operator and operand type. Operand mismatches and invalid constant tests can reject an expression before it acquires a result type.
:::
