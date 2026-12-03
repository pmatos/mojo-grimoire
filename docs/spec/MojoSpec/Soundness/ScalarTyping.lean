import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression typing" =>

:::moduleDocs (fingerprint := "15549585366237320672")
:::

:::readable MojoGrimoire.Soundness.ScalarTyped (fingerprint := "17141154814042200021")
Integers and Booleans have their literal types. A variable refers to the first matching binding, has scalar type, and must be definitely initialized. A unary or binary operator has the result type its checker assigns to the types of its operands.
:::

:::readable MojoGrimoire.Soundness.ScalarTyped.scalar MojoGrimoire.Soundness.scalarInhabited (fingerprint := "4532401929514172822")
Every expression with this typing derivation has integer or Boolean type. Both types have a complete value.
:::
