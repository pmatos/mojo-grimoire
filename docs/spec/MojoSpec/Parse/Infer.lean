import VersoManual
import MojoGrimoire.Parse.Infer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Infer`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Type inference: readable blocks" =>

:::moduleDocs (fingerprint := "588014429393700447")
:::

Type inference for what the parser leaves open: the type of a variable
declared as `var x = e`, and the type of a literal `[e₁, …, eₙ]`. This
module infers statements, functions and the program; inference inside an
expression, and what it expects there, is `MojoGrimoire.Parse.InferExpr`.

A variable takes the type of its initial value, `None` for a call that
returns nothing (#131), unless it declares one. A literal there is
expected to have the declared type of its variable, the type of the
place it is assigned to, or the function's result when it is returned.
A `ref` binding, and a function that returns a reference, keep a place as
it is (`inferTarget`), so a subscript of a struct there is not read
through its getter (#198). `q[i] = v` on a struct that declares
`__getitem__` and `__setitem__` calls the setter, and its value is read
as it is evaluated (`eagerValue`, #191). The `print` statement is a call
of a variable named `print` whose struct type declares `__call__`, and,
with no variable of that name in scope, a call of the program's own
struct or function named `print`, which hides the standard library's
(#244). The value of `_ = p^` is the place `p^`, which the compiler
checks as a transfer but does not move, and `_ = print(…)` is read as
`print(…)` on a line of its own: the `print` statement, whose value is
`None`, or a call, whose value is discarded (#250). The condition of an
`if` or a loop that is an `Int` or a list is tested by its `__bool__`
(`inferCond`, #187).

:::readable MojoGrimoire.Parse.eagerValue (fingerprint := "1235852850142766857")
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as the compiler does: a subscript read late there is a call of
its getter as a method (#191).
:::

:::readable MojoGrimoire.Parse.inferPrint (fingerprint := "16206445585531846833")
*Definition: `print`.* `print(…)` is a call of the `__call__` of a
variable named `print` whose struct declares one, its arguments expected
to have the types of that method's parameters (#191); with no variable
of that name in scope, a call of the program's own struct or function
named `print`, which hides the standard library's (`builtinPrint`,
#244); and otherwise the `print` statement, whose arguments are expected
to have no type.
:::

:::readable MojoGrimoire.Parse.inferCond (fingerprint := "2481168706452734523")
*Definition: a condition.* The condition of an `if` or a loop that is an
$`\mathsf{Int}` or a list is its test $`\mathsf{truth}\ c`, which borrows
a bare $`p\,\hat{}` (`toBool`, #187). Any other condition stays as
inference gives it: one of struct type waits for #195.
:::

:::readable MojoGrimoire.Parse.inferTarget MojoGrimoire.Parse.inferStmt MojoGrimoire.Parse.inferBlock (fingerprint := "6936356694231806665")
*Definition: statements.* `var x = e` declares $`x` with the type of $`e`,
$`\mathsf{None}` for a call that returns nothing (#131),
and `ref x = e` binds $`x` with the type of $`e`; $`x` may change what
it points to when $`e`, once inferred, may (`TyEnv.mutableAt`), so also
when it is a call of a method or of `__call__` that returns a reference
through a `mut` parameter, or a place of a variable that may change, also
through $`q\,\hat{}`, whose transfer has no effect there (#191). An initial value is
expected to have the declared type of its variable, an assigned value the
type of the place it is assigned to, and a returned value the function's
result. The target of a `ref` binding, and the value a function that
returns a reference returns, keep a place as it is (`inferTarget`), so a
subscript of a struct there is not read through its getter (#198).
$`q[i] = e` on a struct that declares `__getitem__` and `__setitem__`
calls the setter, $`e` read by `eagerValue`; with a getter and no setter
it stays an assignment, which the checker rejects.
$`p \mathrel{\mathit{op}{=}} e` calls the in-place method of $`p`'s
struct (`inPlaceMethod`), which the checker reports when the struct lacks
it, and is otherwise `p = p op e`, with no method of $`e`'s struct
reflected. `print(…)` calls the `__call__` of a variable named `print`
whose struct declares one (#191); with no variable of that name in scope,
it calls the program's own struct or function named `print`, which hides
the standard library's (`inferPrint`, `builtinPrint`, #244).
$`\_ = p\,\hat{}` discards the place $`p\,\hat{}`, which the compiler
checks as a transfer but does not move, and
$`\_ = \mathsf{print}(\ldots)` is read as `print(…)` on a line of its
own: the `print` statement, whose value is $`\mathsf{None}`, or a call,
whose value is discarded (#250). The condition of an `if` or a loop is
inferred by `inferCond`, which tests an $`\mathsf{Int}` or a list (#187).
A block is inferred in order, each statement seeing the variables declared before it;
the variables of an inner block do not leave it.
:::

:::readable MojoGrimoire.Parse.inferFun MojoGrimoire.Parse.inferStruct MojoGrimoire.Parse.inferProgram MojoGrimoire.Parse.inferRaw MojoGrimoire.Parse.parse (fingerprint := "13009539442513683189")
*Definition: parsing a program.* Inference starts each function from its
parameters, and each destructor from `self`. The values a function returns
are expected to have its result type, unless it returns a reference: then
none is expected, since a literal is no place. Parsing a program lexes and
parses its text, marks the types whose name a variable hides
(`markHidden`), replaces `Self` in each struct's methods (`resolveSelf`),
and then infers inside every declaration (`inferRaw`). The initializers a struct declares before its last (`replacedInits`) are left as parsed: nothing runs them. It does not check
the constructs outside the subset, which the driver's `parseSubset` does.
:::
