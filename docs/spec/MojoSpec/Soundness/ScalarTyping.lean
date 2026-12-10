import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs (fingerprint := "15702938107468714738")
:::

The scalar expression rules assign types to literals, variable references, field and element reads, calls, constructions, the standard library's `len` of an `Int` or of a list variable, the standard library's `print` of values it writes, and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ValueTy (fingerprint := "10594879266749144482")
*Definition: the types of values.* A scalar expression has the type `Int`, `Bool` or, for a call of a function that returns nothing, `None`.
:::

:::readable MojoGrimoire.Soundness.exists_zip_of_mem MojoGrimoire.Soundness.exists_zip_of_mem_left (fingerprint := "16056513397529631944")
When two lists have the same length, each element of either is paired with an element of the other.
:::

:::readable MojoGrimoire.Soundness.MutChangeable MojoGrimoire.Soundness.MutArgChangeable MojoGrimoire.Soundness.MutChangeable.of_args MojoGrimoire.Soundness.canChange_readOnly (fingerprint := "4565739484864482965")
The variables that a call passes to its `mut` parameters may change when each of them, where it is in scope, may be changed. That holds when each argument that is a variable passed to a `mut` parameter may be changed. A variable that may be changed is no `read` parameter.
:::

:::readable MojoGrimoire.Soundness.mutNames MojoGrimoire.Soundness.NotConstruct MojoGrimoire.Soundness.ScalarTypedAs MojoGrimoire.Soundness.ScalarTyped MojoGrimoire.Soundness.ScalarTypedAs.strict (fingerprint := "1291788951572965349")
Integer and Boolean literals have their respective types. A variable that is owned, `read` or `mut`, and no reference, has the scalar type of its innermost binding. Where a condition holds, such as reachability on a path whose ownership is validated, it must also be definitely initialized; the ordinary typing requires this always. An element read `xs[i]` of a list variable that is no reference has the scalar type of the list's elements. Its index has type `Int`, and the same initialization requirement applies to `xs`. A call of `f` that no variable hides and that runs no code of a struct has the result type of the function `f` that it runs, which has scalar and struct parameters and no origin, whatever its name; it passes one argument of each parameter's type, a variable that may be changed for each `mut` parameter, and no variable to two `mut` parameters: the variables it passes to them, in order, are pairwise distinct. A call of `len` with one argument, in a program that declares no struct and no function of that name and in which no variable of that name is visible, is the standard library's `len` of an `Int`, a SIMD vector of width one, or of a list variable that is no reference, initialized where the condition holds, and has the type `Int`. A call of `print` with arguments that `print` writes, in a program that declares no struct and no function of that name and in which no variable of that name is visible, has the type `None`, and each of its arguments is typed at an `Int` or a `Bool`. For a unary or binary expression, the operator and its operand types determine the result type, and no operand is a construction. A field read `x.f`, through any number of fields, of a `read` variable of a struct type has the type that the struct declarations give it, an `Int` or a `Bool`. A construction `S(...)` of a struct that no variable hides passes one argument of its type for each field, and has the type `S`.
:::

:::readable MojoGrimoire.Soundness.unaryTy_scalar MojoGrimoire.Soundness.binaryTy_scalar MojoGrimoire.Soundness.unaryTy_result MojoGrimoire.Soundness.binaryTy_result (fingerprint := "12296107977759738886")
An operator applies only to `Int` and `Bool` operands, and gives an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedAs.valueTy (fingerprint := "4622364195070187331")
Every typed expression that is no construction has type `Int`, `Bool` or `None`.
:::

:::readable MojoGrimoire.Soundness.exprShape MojoGrimoire.Soundness.ScalarTypedAs.shape (fingerprint := "4283752200436249529")
The rules type only literals, places, calls and operators.
:::
