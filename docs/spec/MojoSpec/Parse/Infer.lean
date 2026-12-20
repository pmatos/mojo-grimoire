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
it is (`inferTarget`), so a subscript of a user struct there is not read
through its getter. A range subscript produces a value even here.
`q[i] = v` on a struct that declares
`__getitem__` and `__setitem__` calls the setter, and its value is read
as it is evaluated (`eagerValue`). The `print` statement is a call
of a variable named `print` whose struct type declares `__call__`, and,
with no variable of that name in scope, a call of the program's own
struct or function named `print`, which hides the standard library's. The value of `_ = p^` is the place `p^`, which Mojo
checks as a transfer but does not move, and `_ = print(…)` is read as
`print(…)` on a line of its own: the `print` statement, whose value is
`None`, or a call, whose value is discarded. The condition of an
`if` or a loop that is an `Int` or a list is tested by its `__bool__`
(`inferCond`). A function that returns a reference borrows a returned
$`p\,\hat{}`: it is the place $`p\,\hat{}` (`borrowReturned`).

:::readable MojoGrimoire.Parse.eagerValue
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as Mojo does: a subscript read late there is a call of
its getter as a method.
:::

:::readable MojoGrimoire.Parse.eagerElems MojoGrimoire.Parse.eagerList MojoGrimoire.Parse.standing
*Rule: a literal that stands.* Where a literal initializes a list, an
array or an $`\mathsf{Int}` in a declaration of a variable, a typed discard, an
assignment or a `return` that gives its type, each of its elements is read in its turn, at any depth. So a subscript read late is a
call of its getter as a method there too: in
`var q: List[Int] = [g[1], bump(g.v)]`, the getter runs before `bump`.
A literal that gives a variable its type reads such a subscript late.
An element $`[e]` expected as an $`\mathsf{Int}`, whose element has that
type, stays a literal $`[e]_{\mathsf{Int}}` there and is built in its turn:
`var ys: List[Int] = [[x], inc(x)]` reads `x` before `inc` changes it.
Anywhere else, as in an argument, it is `e` itself.
:::

:::readable MojoGrimoire.Parse.keptLiteral
*Rule: a literal as the value of an element.* An element of an
$`\mathsf{Int}` takes its value as an argument of its setter. A literal
$`[e]` given to it stays a literal, which is an operation: it is done with
what $`e` reads before the setter reads the index.
:::

:::readable MojoGrimoire.Parse.writtenSetter
*Rule: a setter called by name.* `S.__setitem__(q, i, v)` on a line of its
own is the method call `q.__setitem__(i, v)`. Only the assignment
`q[i] = v` checks the type of `v` against what the getter gives.
:::

:::readable MojoGrimoire.Parse.inferPrint
*Definition: `print`.* `print(…)` is a call of the value of a variable
named `print` of a function type, or of the `__call__` of a
variable named `print` whose struct declares one, its arguments expected
to have the types of that method's parameters; with no variable
of that name in scope, a call of the program's own struct or function
named `print`, which hides the standard library's (`builtinPrint`).
Otherwise the standard library's `print` takes arguments with no declared
parameter type. In a nested literal its first element may supply the type
of the others (`TyEnv.printArg`). Each bare `p^` is borrowed, also when the
call supplies a value.
:::

:::readable MojoGrimoire.Parse.inferCond
*Definition: a condition.* The condition of an `if` or a loop that is an
$`\mathsf{Int}` or a list is its test $`\mathsf{truth}\ c`, which borrows
a bare $`p\,\hat{}`. A struct that declares `__bool__` calls it, so a bare
$`p\,\hat{}` follows the convention of `self` as in any call (`toBool`). A struct without that
method, an array, a function value or a value of type `None` also gets the test
$`\mathsf{truth}\ c`. It gives `missingMethod` for `__bool__` after the
condition itself has a type and before a read or copy of its value.
Other conditions stay as inference gives them.
:::

:::readable MojoGrimoire.Parse.inferTarget MojoGrimoire.Parse.inferStmt MojoGrimoire.Parse.inferBlock MojoGrimoire.Parse.inferSimpleStmt (pin := MojoGrimoire.Parse.TyEnv.stringTemporary) (pin := MojoGrimoire.Parse.TyEnv.rangeRead) (pin := MojoGrimoire.Parse.InferredPlace.read) (pin := MojoGrimoire.Check.bindsSourceName)
*Definition: statements.* A written type resolves its collection
names in the scope before the declaration (`collectionType`).
`var x = e` declares $`x` with the type of $`e`,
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
subscript of a user struct there is not read through its getter.
A range subscript gives an element without a memory origin. The name
of a function of the program there is the function as a value, which has no
location to bind.
A binding `ref x = xs.index(v)` names a mutable integer temporary.
Changing that integer does not change the list. A computed String
and the result of its conversion to `Int` also have mutable storage
in such a binding, and so does a quoted literal, which becomes a `String`,
unless it is copied explicitly, which keeps the literal type
(`materialized`).
A binding `ref x = p^` borrows the transfer (`borrowedTransfer`).
For a type used by value, such as `Int`, inference already turned
`p^` into `p`. Otherwise the target is the place `transferred p`.
$`q[i] = e` on a struct that declares `__getitem__` and `__setitem__`
calls the setter, $`e` read by `eagerValue`, and a literal $`e` read as the
value of a declaration of the setter's type is (`standing`); a literal
index $`i` stays one when the getter takes it `mut` or `ref`, whatever the
setter takes (`indexArg`); with a getter and no setter
it stays an assignment, which validation rejects.
$`p \mathrel{\mathit{op}{=}} e` calls the in-place method of $`p`'s
struct (`inPlaceMethod`), which validation reports when the struct lacks
it. For a String `s`, `s += e` borrows `s` for mutation and `e` for
reading. It calls the operator's own append, which requires a mutable
`s` before it types `e`. `p *= e` on a String or a literal calls
`__imul__`, which validation reports, since neither declares it. Other augmented assignments give `p = p op e`, with no
method of $`e`'s struct reflected. `print(…)` calls the `__call__` of a variable named `print`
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
A `ref` bound to an explicit copy of a range or to `iter(r)` names a
fresh variable, even for a range in an array. A direct binding of
`r.__iter__()` stays a reference binding. The element given by `next(r)`
or `r.__next__()` also gets its own mutable storage in a `ref`
binding. A copy of an integer field has type
`Int` and follows the ordinary rule for that type. A reference binding
hides an outer name even if it has no inferred type. In an annotation
that name still denotes a local reference when its binding gives fresh
storage, as with a copied range or the result of a list search.
The condition of an `if` or a `while` is
inferred by `inferCond`, which tests an $`\mathsf{Int}`, a `String` or a list.
The header of `for x in r:` takes a range value in the enclosing
scope. It declares a private cursor initialized with a copy of that
value, then a loop that tests the cursor for another element. Each
iteration first takes that element into a fresh binding of `x`, or
discards it for `_`. The element type determines the counter's type. It is `Int` for every loop that runs.
A Boolean bound gives `Bool` while the body is typed, before the
numeric constraint applies. A direct reference to the binding may change its
value without affecting the cursor. The cursor name includes the number
of names in scope, which increases with each new cursor, so that the
loops in scope have distinct cursors.
A list loop instead binds the source once and uses the element type of
the list. Forward iteration takes ownership when given a new list or
a transfer. Iteration over a list place or a reversed view borrows it.
A block is inferred in order, each statement seeing the variables declared before it;
the variables of an inner block do not leave it. A bare name in a
`return` that spells the result's `out` parameter is rejected even when
an inner variable shadows it. Other returned expressions initialize the
`out` parameter before the function exits.
:::

:::readable MojoGrimoire.Parse.borrowReturned MojoGrimoire.Parse.borrowReturnedIn
*Definition: a returned transfer.* In a function that returns a reference,
each returned $`p\,\hat{}`, also inside an `if` or a loop, is the place
$`p\,\hat{}`: Mojo borrows $`p` there and does not move it. The reference
names $`p`, and its origin is checked as for `return p`. Unlike `return p`,
the value $`p` must be whole, and $`p` may be neither a borrowed parameter
nor an element or a place reached through a `ref` binding. A `var`
parameter returned this way lives until the `return`.
:::

:::readable MojoGrimoire.Parse.FunDecl.inferStart MojoGrimoire.Parse.inferFun MojoGrimoire.Parse.inferStruct MojoGrimoire.Parse.inferProgram MojoGrimoire.Parse.inferRaw MojoGrimoire.Parse.parse
*Definition: parsing a program.* Inference resolves the collection
names in a signature (`collectionTypes`) and starts each function from its
parameters, and each destructor from `self`, with the structs that the
program's declarations resolve in their order (`resolvedInOrder`). The values a function returns
are expected to have its result type, a reference's included: a literal
returned there is checked against it before it is found to be no
location. Reading a program splits
its text into tokens and reads its syntax, binds the builtin type names
that a struct of the program takes (`bindBuiltinNames`), marks the types
whose name a variable hides (`markHidden`) and the fields of the type `List`
(`markPreludeFields`), replaces `Self` in each
struct's fields and methods (`resolveSelf`), gives each loop counter and
declaration that shadows a variable of an enclosing block a name of its
own (`unshadow`), gives each
declaration of a set of
overloads a name of its own (`renameOverloads`), gives each struct the
default bodies of the traits it declares, and each trait its parents'
methods (`supplyTraitMethods`), supplies comparison
methods from the declared traits (`supplyComparisons`) and infers inside
every declaration
(`inferRaw`).
The initializers a struct declares before its last (`replacedInits`) are
left as written: nothing runs them. The constructs outside the subset
are found apart, by `parseSubset`.
:::

:::readable MojoGrimoire.Parse.bindTargets
*Rule: a destination in its block.* The values that a write saves before
it runs, as *Destinations of writes* says, are declared in order in the
block of the write, each in scope for the next and for the write. The
element that `p op= e` reads through a getter, to write it through a
setter, is read after the value (`lateStore`).
:::

```pins
MojoGrimoire.Parse.FunDecl.inferStart 3901027189710351373

MojoGrimoire.Parse.eagerValue 2096269100902916600

MojoGrimoire.Parse.keptLiteral 7299815955385792324

MojoGrimoire.Parse.eagerElems 1675798900515978793

MojoGrimoire.Parse.eagerList 6816369364459151562

MojoGrimoire.Parse.standing 6761066919288675574

MojoGrimoire.Parse.writtenSetter 6928292950326490282

MojoGrimoire.Parse.inferPrint 15213641826358360659

MojoGrimoire.Parse.inferCond 1916471872781551724

MojoGrimoire.Parse.inferTarget 14186324085729069611

MojoGrimoire.Parse.inferStmt 14011551156720261602

MojoGrimoire.Parse.inferBlock 5840319207481938195

MojoGrimoire.Parse.borrowReturned 12098330295528288373

MojoGrimoire.Parse.borrowReturnedIn 5092643093023748585

MojoGrimoire.Parse.inferFun 10865010196229957111

MojoGrimoire.Parse.inferStruct 13132887456875034511

MojoGrimoire.Parse.inferProgram 4060455841705857783

MojoGrimoire.Parse.inferRaw 13608148263022240627

MojoGrimoire.Parse.parse 11898110500683748399

MojoGrimoire.Parse.TyEnv.rangeRead 75836045243639530

MojoGrimoire.Parse.InferredPlace.read 5892124387374544180

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Parse.bindTargets 18240479074410525454

MojoGrimoire.Parse.inferSimpleStmt 12025918395720562173

MojoGrimoire.Parse.TyEnv.stringTemporary 13431381741470269363
```
