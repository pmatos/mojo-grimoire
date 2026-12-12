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

:::moduleDocs
:::

Type inference for what a program leaves open: the type of a variable
declared as `var x = e`, and the type of a literal `[e₁, …, eₙ]`. This
section infers statements, functions and the program; inference inside
an expression, and what it expects there, is the section before.

A variable takes the type of its initial value, `None` for a call that
returns nothing, unless it declares one. A literal there is
expected to have the declared type of its variable, the type of the
place it is assigned to, or the function's result when it is returned.
A `ref` binding, and a function that returns a reference, keep a place as
it is (`inferTarget`), so a subscript of a struct there is not read
through its getter. `q[i] = v` on a struct that declares
`__getitem__` and `__setitem__` calls the setter, and its value is read
as it is evaluated (`eagerValue`). The `print` statement is a call
of a variable named `print` whose struct type declares `__call__`, and,
with no variable of that name in scope, a call of the program's own
struct or function named `print`, which hides the standard library's. The value of `_ = p^` is the place `p^`, which Mojo
checks as a transfer but does not move, and `_ = print(…)` is read as
`print(…)` on a line of its own: the `print` statement, whose value is
`None`, or a call, whose value is discarded. The condition of an
`if` or a loop that is an `Int` or a list is tested by its `__bool__`
(`inferCond`).

:::readable MojoGrimoire.Parse.eagerValue
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as Mojo does: a subscript read late there is a call of
its getter as a method.
:::

:::readable MojoGrimoire.Parse.inferPrint
*Definition: `print`.* `print(…)` is a call of the value of a variable
named `print` of a function type, or of the `__call__` of a
variable named `print` whose struct declares one, its arguments expected
to have the types of that method's parameters; with no variable
of that name in scope, a call of the program's own struct or function
named `print`, which hides the standard library's (`builtinPrint`); and otherwise the `print` statement, whose arguments are expected
to have no type.
:::

:::readable MojoGrimoire.Parse.inferCond
*Definition: a condition.* The condition of an `if` or a loop that is an
$`\mathsf{Int}`, a list or a function value is its test
$`\mathsf{truth}\ c`, which borrows a bare $`p\,\hat{}`, and which a
function value, having no `__bool__`, fails; a struct condition is the call of its `__bool__`,
which a bare $`p\,\hat{}` moves as a call does (`toBool`). Any other
condition stays as inference gives it, so a struct that declares no
`__bool__` is not specified.
:::

:::readable MojoGrimoire.Parse.inferTarget MojoGrimoire.Parse.inferStmt MojoGrimoire.Parse.inferBlock
*Definition: statements.* `var x = e` declares $`x` with the type of $`e`,
$`\mathsf{None}` for a call that returns nothing,
and `ref x = e` binds $`x` with the type of $`e`; $`x` may change what
it points to when $`e`, once inferred, may (`TyEnv.mutableAt`), so also
when it is a call of a method or of `__call__` that returns a reference
through a `mut` parameter, or a place of a variable that may change, also
through $`q\,\hat{}`, whose transfer has no effect there, unless the place
goes through an element of $`q\,\hat{}` (`elementThroughTransfer`). An
initial value is
expected to have the declared type of its variable, an assigned value the
type of the place it is assigned to, and a returned value the function's
result. The target of a `ref` binding, and the value a function that
returns a reference returns, keep a place as it is (`inferTarget`), so a
subscript of a struct there is not read through its getter; the name of
a function of the program there is the function as a value, which has no
location to bind.
$`q[i] = e` on a struct that declares `__getitem__` and `__setitem__`
calls the setter, $`e` read by `eagerValue`; with a getter and no setter
it stays an assignment, which validation rejects.
$`p \mathrel{\mathit{op}{=}} e` calls the in-place method of $`p`'s
struct (`inPlaceMethod`), which validation reports when the struct lacks
it, and is otherwise `p = p op e`, with no method of $`e`'s struct
reflected. `print(…)` calls the `__call__` of a variable named `print`
whose struct declares one; with no variable of that name in scope,
it calls the program's own struct or function named `print`, which hides
the standard library's (`inferPrint`, `builtinPrint`).
$`\_ = p\,\hat{}` discards the place $`p\,\hat{}`, which Mojo
checks as a transfer but does not move, and
$`\_ = \mathsf{print}(\ldots)` is read as `print(…)` on a line of its
own: the `print` statement, whose value is $`\mathsf{None}`, or a call,
whose value is discarded. The value of the typed discard $`\_ : t = e`
is expected to have the type $`t`, and $`\_` stays out of scope.
A stand-alone call of an array's `unsafe_get` discards its returned
reference without copying the element.
The condition of an `if` or a loop is
inferred by `inferCond`, which tests an $`\mathsf{Int}` or a list.
A block is inferred in order, each statement seeing the variables declared before it;
the variables of an inner block do not leave it. A bare name in a
`return` that spells the result's `out` parameter is rejected even when
an inner variable shadows it. Other returned expressions initialize the
`out` parameter before the function exits.
:::

:::readable MojoGrimoire.Parse.FunDecl.inferStart MojoGrimoire.Parse.inferFun MojoGrimoire.Parse.inferStruct MojoGrimoire.Parse.inferProgram MojoGrimoire.Parse.inferRaw MojoGrimoire.Parse.parse
*Definition: parsing a program.* Inference starts each function from its
parameters, and each destructor from `self`, with the structs that the
program's declarations resolve in their order (`resolvedInOrder`). The values a function returns
are expected to have its result type, a reference's included: a literal
returned there is checked against it before it is found to be no
location. Reading a program splits
its text into tokens and reads its syntax, binds the builtin type names
that a struct of the program takes (`bindBuiltinNames`), marks the types
whose name a variable hides (`markHidden`), replaces `Self` in each
struct's methods (`resolveSelf`), gives each declaration that shadows a
variable of an enclosing block a name of its own (`unshadow`), gives each
declaration of a set of
overloads a name of its own (`renameOverloads`), and then infers inside
every declaration
(`inferRaw`).
The initializers a struct declares before its last (`replacedInits`) are
left as written: nothing runs them. The constructs outside the subset
are found apart, by `parseSubset`.
:::

```pins
MojoGrimoire.Parse.FunDecl.inferStart 7069911409007973381

MojoGrimoire.Parse.eagerValue 11363361738237189547

MojoGrimoire.Parse.inferPrint 17255371442859981919

MojoGrimoire.Parse.inferCond 12066116806913132507

MojoGrimoire.Parse.inferTarget 13506630244266960222

MojoGrimoire.Parse.inferStmt 9496928668905413749

MojoGrimoire.Parse.inferBlock 785740109414039267

MojoGrimoire.Parse.inferFun 5534583209383376787

MojoGrimoire.Parse.inferStruct 742873788409435395

MojoGrimoire.Parse.inferProgram 880958361962294933

MojoGrimoire.Parse.inferRaw 15056420546763097128

MojoGrimoire.Parse.parse 11898110500683748399
```
