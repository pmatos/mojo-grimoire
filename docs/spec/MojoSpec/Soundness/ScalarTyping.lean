import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs (fingerprint := "10689320033812419016")
:::

The scalar expression rules assign types to literals, variable references, calls with no arguments and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ValueTy MojoGrimoire.Soundness.ValueTy.ofScalar (fingerprint := "16620201420318746909")
*Definition: the types of values.* A scalar expression has the type `Int`, `Bool` or, for a call of a function that returns nothing, `None`.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedAs MojoGrimoire.Soundness.ScalarTyped MojoGrimoire.Soundness.ScalarTypedAs.strict (fingerprint := "11198095061130522509")
Integer and Boolean literals have their respective types. A variable has the scalar type of its innermost binding. Where a condition holds, such as reachability on a path whose ownership is validated, it must also be definitely initialized; the ordinary typing requires this always. A call `f()` that no variable hides has the result type of the function `f` that it runs, which takes no parameters and has no origin. For a unary or binary expression, the operator and its operand types determine the result type.
:::

:::readable MojoGrimoire.Soundness.unaryTy_scalar MojoGrimoire.Soundness.binaryTy_scalar MojoGrimoire.Soundness.unaryTy_result MojoGrimoire.Soundness.binaryTy_result (fingerprint := "12296107977759738886")
An operator applies only to `Int` and `Bool` operands, and gives an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedAs.valueTy MojoGrimoire.Soundness.valueInhabited MojoGrimoire.Soundness.scalarInhabited (fingerprint := "14086956312945118037")
Every typed scalar expression has type `Int`, `Bool` or `None`. Each of these types has at least one value, and each scalar type at least one fully initialized value.
:::
