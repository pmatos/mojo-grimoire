import VersoManual
import MojoGrimoire.Soundness.ScalarTyping
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expression types" =>

:::moduleDocs
:::

The scalar expression rules assign types to literals, variable references, reads through references to scalars, field and element reads, calls, constructions, the standard library's `len` of an `Int` or of a list variable, the standard library's `print` of values it writes, and applications of unary or binary operators.

:::readable MojoGrimoire.Soundness.ValueTy
*Definition: the types of values.* A scalar expression has the type `Int`, `Bool` or, for a call of a function that returns nothing, `None`.
:::

:::readable MojoGrimoire.Soundness.exists_zip_of_mem MojoGrimoire.Soundness.exists_zip_of_mem_left
When two lists have the same length, each element of either is paired with an element of the other.
:::

:::readable MojoGrimoire.Soundness.varRoot MojoGrimoire.Soundness.varRoot_alias
*Definition: the variable a name reaches.* A name reaches the variable `y` when the variable it finds is a reference whose only origin is the whole variable `y`, and reaches itself otherwise.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.PlainVar MojoGrimoire.Soundness.ScalarCheck.PlainVar.root
*Definition: a variable that is no reference.* The variable that a name finds, if any, is not an alias bound with `ref`. This includes the constructing receiver of an initializer. Such a name reaches itself.
:::

:::readable MojoGrimoire.Soundness.MutChangeable MojoGrimoire.Soundness.MutArgChangeable MojoGrimoire.Soundness.MutChangeable.of_args MojoGrimoire.Soundness.canChange_readOnly
The variables that a call passes to its `mut` parameters may change when each of them, where it is in scope, may be changed. That holds when each argument that is a variable passed to a `mut` parameter may be changed. A variable that may be changed is no `read` parameter.
:::

:::readable MojoGrimoire.Soundness.Forwarded
A forwarded argument of a read-only struct parameter names a read-only struct parameter of the caller or one of its fields. Its path must lead to the type of the receiving parameter. This rule types the borrow directly. Every other argument under the scalar-root rule requires its own expression derivation.
:::

:::readable MojoGrimoire.Soundness.CallPolicy MojoGrimoire.Soundness.CallPolicy.roots
The call rule selects eligible parameters, direct borrows and validation requirements. With mutation restricted to scalar roots, mutable arguments must reach distinct changeable variables.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedIn MojoGrimoire.Soundness.mutNames MojoGrimoire.Soundness.NotConstruct MojoGrimoire.Soundness.ScalarTypedAs MojoGrimoire.Soundness.ScalarTyped MojoGrimoire.Soundness.ScalarTypedIn.strict
Integer and Boolean literals have their respective types. A variable that is owned, `read` or `mut`, and no reference, has the scalar type of its innermost binding. Where a condition holds, such as reachability on a path whose ownership is validated, it must also be definitely initialized; the ordinary typing requires this always. A reference of type `Int` or `Bool` whose only origin is a whole variable, and which may point into no temporary, has its declared type, and where the condition holds the variable that its origin names must be definitely initialized. An element read `xs[i]` of a list variable that is no reference has the scalar type of the list's elements. Its index has type `Int`, and the same initialization requirement applies to `xs`. A call of `f` that no variable hides and that runs no code of a struct has the result type of the function `f` that it runs, which has scalar and struct parameters and no origin, whatever its name; it passes one argument of each parameter's type, subject to the call rule for direct borrows and exclusive access. A call of `len` with one argument, in a program that declares no struct and no function of that name and in which no variable of that name is visible, is the standard library's `len` of an `Int`, a SIMD vector of width one, or of a list variable that is no reference, initialized where the condition holds, and has the type `Int`. A call of `print` with arguments that `print` writes, in a program that declares no struct and no function of that name and in which no variable of that name is visible, has the type `None`, and each of its arguments is typed at an `Int` or a `Bool`. For a unary or binary expression, the operator and its operand types determine the result type, and no operand is a construction. A field read `x.f`, through any number of fields, of a `read` or `mut` parameter of a struct type has the type that the struct declarations give it, an `Int` or a `Bool`. A field of the receiver under construction has the same rule when the field path is initialized, even if other fields are still blank. A construction `S(...)` of a struct that no variable hides has type `S`. Fieldwise construction takes an argument of the declared type for each field. Explicit construction takes an argument for each parameter after `out self`, observing the scalar-root argument rule.
:::

:::readable MojoGrimoire.Soundness.unaryTy_scalar MojoGrimoire.Soundness.binaryTy_scalar MojoGrimoire.Soundness.unaryTy_result MojoGrimoire.Soundness.binaryTy_result
An operator applies only to `Int` and `Bool` operands, and gives an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.ScalarTypedIn.valueTy
Every typed expression that is no construction has type `Int`, `Bool` or `None`.
:::

:::readable MojoGrimoire.Soundness.exprShape MojoGrimoire.Soundness.ScalarTypedIn.shape
The rules type only literals, places, calls and operators.
:::

```pins
MojoGrimoire.Soundness.ValueTy 10594879266749144482

MojoGrimoire.Soundness.exists_zip_of_mem 1900744821770028026

MojoGrimoire.Soundness.exists_zip_of_mem_left 14271938736871072377

MojoGrimoire.Soundness.varRoot 13120122405866657551

MojoGrimoire.Soundness.varRoot_alias 6037227084131385679

MojoGrimoire.Soundness.ScalarCheck.PlainVar 18206225389412260714

MojoGrimoire.Soundness.ScalarCheck.PlainVar.root 1991135225265053282

MojoGrimoire.Soundness.MutChangeable 11405601302058308915

MojoGrimoire.Soundness.MutArgChangeable 5948621004712863840

MojoGrimoire.Soundness.MutChangeable.of_args 16690815016353577201

MojoGrimoire.Soundness.canChange_readOnly 16549230335628625440

MojoGrimoire.Soundness.mutNames 3978851282989723235

MojoGrimoire.Soundness.NotConstruct 15543105932032185063

MojoGrimoire.Soundness.ScalarTypedAs 16396767908397980703

MojoGrimoire.Soundness.ScalarTyped 119412359436885317

MojoGrimoire.Soundness.ScalarTypedIn.strict 15206008459854988605

MojoGrimoire.Soundness.unaryTy_scalar 16761452229570530387

MojoGrimoire.Soundness.binaryTy_scalar 3059613446073598891

MojoGrimoire.Soundness.unaryTy_result 14063024230254824500

MojoGrimoire.Soundness.binaryTy_result 5677638745386628449

MojoGrimoire.Soundness.ScalarTypedIn.valueTy 3108967948114943734

MojoGrimoire.Soundness.exprShape 5892404942362041665

MojoGrimoire.Soundness.ScalarTypedIn.shape 16248426791451029564

MojoGrimoire.Soundness.Forwarded 3450576476309271127

MojoGrimoire.Soundness.CallPolicy 1509847526294823493

MojoGrimoire.Soundness.CallPolicy.roots 5334275074588059034

MojoGrimoire.Soundness.ScalarTypedIn 10855354906856563924
```
