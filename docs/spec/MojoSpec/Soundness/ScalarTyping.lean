import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs (fingerprint := "15549585366237320672")
:::

The scalar expression rules assign types to literals, variable references and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ScalarTyped (fingerprint := "17141154814042200021")
Integer and Boolean literals have their respective types. A variable has the scalar type of its innermost binding and must be definitely initialized. For a unary or binary expression, the operator and its operand types determine the result type.
:::

:::readable MojoGrimoire.Soundness.ScalarTyped.scalar MojoGrimoire.Soundness.scalarInhabited (fingerprint := "4532401929514172822")
Every expression with a scalar typing derivation has type Int or Bool. Each of these types has at least one fully initialized value.
:::
