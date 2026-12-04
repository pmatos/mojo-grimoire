import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs (fingerprint := "13771345938075530997")
:::

The scalar expression rules assign types to literals, variable references and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ScalarTypedAs MojoGrimoire.Soundness.ScalarTyped MojoGrimoire.Soundness.ScalarTypedAs.strict (fingerprint := "15211242414487932539")
Integer and Boolean literals have their respective types. A variable has the scalar type of its innermost binding. Where a condition holds, such as reachability on a path whose ownership is validated, it must also be definitely initialized; the ordinary typing requires this always. For a unary or binary expression, the operator and its operand types determine the result type.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedAs.scalar MojoGrimoire.Soundness.scalarInhabited (fingerprint := "6444979256902040509")
Every expression with a scalar typing derivation has type Int or Bool. Each of these types has at least one fully initialized value.
:::
