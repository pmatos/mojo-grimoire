import VersoManual
import MojoGrimoire.Parse.InferStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of simple statements" =>

:::moduleDocs
:::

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
(`inferCond`).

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
of the others (`TyEnv.printArgs`). Each bare `p^` is borrowed, also when the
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

:::readable MojoGrimoire.Parse.inferTarget MojoGrimoire.Parse.askedVariable MojoGrimoire.Parse.inferSimpleStmt (pin := MojoGrimoire.Parse.TyEnv.stringTemporary) (pin := MojoGrimoire.Parse.TyEnv.rangeRead) (pin := MojoGrimoire.Parse.InferredPlace.read) (pin := MojoGrimoire.Check.bindsSourceName)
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
When the place holds a view, $`x` is that place, so `x = xs[1:]` gives it another view, and
so is `ref x = o.value()` of an `Optional` that holds one.
`ref x = s[i]` binds what the `__getitem__` of the struct of $`s` gives: its
reference, or a temporary that holds its value.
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
setter takes (`indexArg`); with no setter
and a getter that returns a value it stays an assignment, which
validation rejects.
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
reference without copying the element, and a view on a line of its own is discarded
as `_ = e` does.
A `ref` bound to an explicit copy of a range or to `iter(r)` names a
fresh variable, even for a range in an array. A direct binding of
`r.__iter__()` stays a reference binding. The element given by `next(r)`
or `r.__next__()` also gets its own mutable storage in a `ref`
binding. A `ref` bound to a subscript of a struct binds what the getter
gives, a reference or a value of its own, which no setter stores back. Any other value, such as an explicit copy or the result of a
call, gets its own storage as the section on references bound to values
says (`valueTemporary`). A reference binding
hides an outer name even if it has no inferred type. In an annotation
that name still denotes a local reference when its binding gives fresh
storage, as with a copied range, what `next` gives or the result of a list search.
The condition of an `if` or a `while` is
inferred by `inferCond`, which tests an $`\mathsf{Int}`, a `String` or a list.
A variable declared with the type `Optional` alone holds a value of the type
that its initial value has. So does one declared with another type without its
parameters (`bareDecl`), and `ref x: T = e` needs $`T` to be the type of $`e`
(`misfitRef`).
An augmented assignment to a vector assigns the result of the operator. One whose
value is the name of several functions is an error of its own (`updateValue`).
A declaration whose value is a view gives the variable the type of the
view, and binds it to what the view shows.
A written pointer type that leaves its origin open takes that of the initial
value. The places that a `ref` binding names are kept for the pointers made of it.
:::

:::readable MojoGrimoire.Parse.TyEnv.viewNameChange?
*Rule: the name of a loop over views.* `for c in s.split()` gives $`c` a view in each round. An assignment to
$`c` in the body is `immutablePlace`, whatever its value is. `for var c` makes a variable that can change.
:::

```pins
MojoGrimoire.Parse.writtenSetter 15701984256655071155

MojoGrimoire.Parse.inferPrint 2372692770498794435

MojoGrimoire.Parse.inferCond 13009120242761653497

MojoGrimoire.Parse.inferTarget 5168040282512425711

MojoGrimoire.Parse.inferSimpleStmt 18291411836921102982

MojoGrimoire.Parse.TyEnv.stringTemporary 12940167825762455573

MojoGrimoire.Parse.TyEnv.rangeRead 16806346244926456857

MojoGrimoire.Parse.InferredPlace.read 18181563173730226444

MojoGrimoire.Check.bindsSourceName 11252559561738792655

MojoGrimoire.Parse.askedVariable 211798190777868617

MojoGrimoire.Parse.TyEnv.viewNameChange? 3925273076549725082
```
