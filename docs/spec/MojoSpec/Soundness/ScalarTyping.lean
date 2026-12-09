import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs
:::

The scalar expression rules assign types to literals, variable references, field and element reads, calls, constructions, the standard library's `len` of an `Int` or of a list variable, the standard library's `print` of values it writes, and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ValueTy
*Definition: the types of values.* A scalar expression has the type `Int`, `Bool` or, for a call of a function that returns nothing, `None`.
:::

:::readable MojoGrimoire.Soundness.exists_zip_of_mem MojoGrimoire.Soundness.exists_zip_of_mem_left
When two lists have the same length, each element of either is paired with an element of the other.
:::

:::readable MojoGrimoire.Soundness.mutNames MojoGrimoire.Soundness.NotConstruct MojoGrimoire.Soundness.ScalarTypedAs MojoGrimoire.Soundness.ScalarTyped MojoGrimoire.Soundness.ScalarTypedAs.strict
Integer and Boolean literals have their respective types. A variable has the scalar type of its innermost binding. Where a condition holds, such as reachability on a path whose ownership is validated, it must also be definitely initialized; the ordinary typing requires this always. An element read `xs[i]` has the scalar type of the list's elements. Its index has type `Int`, and the same initialization requirement applies to `xs`. A call of `f` that no variable hides and that runs no code of a struct has the result type of the function `f` that it runs, which has scalar and struct parameters and no origin, whatever its name; it passes one argument of each parameter's type, a variable for each `mut` parameter, and no variable to two `mut` parameters: the variables it passes to them, in order, are pairwise distinct. A call of `len` with one argument, in a program that declares no struct and no function of that name and in which no variable of that name is visible, is the standard library's `len` of an `Int`, a SIMD vector of width one, or of a list variable, initialized where the condition holds, and has the type `Int`. A call of `print` with arguments that `print` writes, in a program that declares no struct and no function of that name and in which no variable of that name is visible, has the type `None`, and each of its arguments is typed at an `Int` or a `Bool`. For a unary or binary expression, the operator and its operand types determine the result type, and no operand is a construction. A field read `x.f`, through any number of fields, of a `read` variable of a struct type has the type that the struct declarations give it, an `Int` or a `Bool`. A construction `S(...)` of a struct that no variable hides passes one argument of its type for each field, and has the type `S`.
:::

:::readable MojoGrimoire.Soundness.unaryTy_scalar MojoGrimoire.Soundness.binaryTy_scalar MojoGrimoire.Soundness.unaryTy_result MojoGrimoire.Soundness.binaryTy_result
An operator applies only to `Int` and `Bool` operands, and gives an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedAs.valueTy
Every typed expression that is no construction has type `Int`, `Bool` or `None`.
:::

:::readable MojoGrimoire.Soundness.exprShape MojoGrimoire.Soundness.ScalarTypedAs.shape
The rules type only literals, places, calls and operators.
:::

```pins
MojoGrimoire.Soundness.ValueTy 10594879266749144482

MojoGrimoire.Soundness.exists_zip_of_mem 1900744821770028026

MojoGrimoire.Soundness.exists_zip_of_mem_left 14271938736871072377

MojoGrimoire.Soundness.mutNames 3978851282989723235

MojoGrimoire.Soundness.NotConstruct 15543105932032185063

MojoGrimoire.Soundness.ScalarTypedAs 1777843218672779915

MojoGrimoire.Soundness.ScalarTyped 119412359436885317

MojoGrimoire.Soundness.ScalarTypedAs.strict 14239113731461110827

MojoGrimoire.Soundness.unaryTy_scalar 16761452229570530387

MojoGrimoire.Soundness.binaryTy_scalar 3059613446073598891

MojoGrimoire.Soundness.unaryTy_result 14063024230254824500

MojoGrimoire.Soundness.binaryTy_result 5677638745386628449

MojoGrimoire.Soundness.ScalarTypedAs.valueTy 4622364195070187331

MojoGrimoire.Soundness.exprShape 5892404942362041665

MojoGrimoire.Soundness.ScalarTypedAs.shape 16661600370935408335
```
