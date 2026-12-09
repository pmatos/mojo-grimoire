import VersoManual
import MojoGrimoire.Check.Env
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Env`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The program's tables: readable blocks" =>

:::moduleDocs
:::

What validation looks up in a program: its structs and functions, the
fields and methods of a struct, the signature of each call and method call,
how the values of a type are copied and destroyed, and which of them
`print` can write. Inference, validation and the destruction of values all
read the signatures of calls here.

:::readable MojoGrimoire.Check.findStruct MojoGrimoire.Check.findFun MojoGrimoire.Check.fieldTy MojoGrimoire.Check.findMethod MojoGrimoire.Check.declaresDestructor MojoGrimoire.Check.fieldOf MojoGrimoire.Check.fieldNames
*Definition: lookups.* Validation finds a struct or a function of the
program by its name, the first one declared with that name, and a field or
method of a struct by its name. A struct declares a destructor if it
declares `__deinit__` or its older name `__del__`. `fieldOf` gives the type of the field
$`f` of a value of type $`t`. Only a struct has fields: when $`t` is
any other type, or a struct with no field $`f`, $`f` is an unknown
attribute of the type, named with the type's name; an unknown struct is
rejected as such. `fieldNames` gives the names of the fields of a struct
type, and none for any other type.
:::

:::readable MojoGrimoire.Check.Signature MojoGrimoire.Check.Signature.allParams MojoGrimoire.Check.funSig
*Definition: signatures.* What a call needs to know of what it calls is
its signature: the parameter that takes a method's receiver, absent for a
function or a construction; its other parameters; its result; for a result
that is a reference, the parameters it points into; and whether the result
has a generic type, which Mojo builds in place whatever type it stands
for. A function's signature takes its parameters as they are declared; a
method's takes the first, `self`, as its receiver. A function's `out`
parameter other than that `self` is its result, not one of its parameters,
and that result has no origin.
:::

:::readable MojoGrimoire.Check.listMethod
*Definition: the methods of a list.* A list of $`t` has two methods, which
take their list `mut` and depend on the number $`n` of arguments of the
call: `append` takes one `var` argument of type $`t` and gives
$`\mathsf{None}`, and `pop` gives a $`t`, a generic result. With
$`n = 0`, `pop` takes no argument; with any other $`n`, it takes one
`read` argument `i` of type $`\mathsf{Int}`, so that a call with two
arguments is an arity mismatch.
:::

:::readable MojoGrimoire.Check.typeName
*Definition: type names.* The name of a type, as Mojo writes it without
its parameters, names the type in an error about its methods or about
the elements of a list literal of that type.
:::

:::readable MojoGrimoire.Check.asCallee MojoGrimoire.Check.findCallee
*Definition: the function a call runs.* A call of $`f` runs the function
$`f`, or, when $`f` is a method callee $`S.m`, the method $`m` of the
struct $`S` as a function, its receiver its first argument; a reflected
callee $`{\sim}S.m` swaps its first two parameters, so that the
reflected operator's operands, evaluated left to right, bind the right
one to `self`.
:::

:::readable MojoGrimoire.Check.lateGetter
*Definition: subscripts read late.* A call of $`S.\mathtt{\_\_getitem\_\_}`
that inference makes of a subscript $`p[i]` is read late when $`S` also
declares `__setitem__`: the subscript is then a place of its own, which
Mojo reads, as it reads a place operand, once every operand of its
operation is evaluated, when it calls the getter. With no setter the
subscript is a value, and the getter is called in order.
:::

:::readable MojoGrimoire.Check.crashFieldTy MojoGrimoire.Check.repeatsFieldwise MojoGrimoire.Check.repeatedFieldwise
*Definition: a repeat of the fieldwise initializer.* An initializer of a
`@fieldwise_init` struct $`S` repeats the one that Mojo
synthesizes when it takes $`\mathsf{out}~\mathsf{self}` of type $`S`,
then one parameter per field, of the field's type, in the order of the
fields, whatever their names, and returns nothing; and either each of
those parameters is `imm` or `var`, in any mix, or each is `imm` or `mut`
and every field is an $`\mathsf{Int}`, a $`\mathsf{Bool}` or `None`
(`crashFieldTy`). The second shape with a `mut` parameter is rejected
as the first is, which Appendix A lists as a divergence. Mojo takes any other initializer as an overload of
the synthesized one, `var` beside `mut` and any `ref` included. A struct
repeats it when it is `@fieldwise_init` and one of its initializers,
in declaration order, equals it.
:::

:::readable MojoGrimoire.Check.callSig MojoGrimoire.Check.methodSig
*Definition: the signature of a call.* $`f(e^*)` constructs the struct
$`f`, when the program declares one, with the parameters of its `__init__`
after `self`, or with one `var` parameter per field if it is
`@fieldwise_init`, and is rejected if it has neither; otherwise it calls
the function $`f`, or the method that the callee $`f` names, with its
receiver as its first argument. A method callee whose struct lacks the
method is `missingMethod` for the in-place method of $`p \mathrel{+}= e`
on a struct that lacks `__iadd__`, and otherwise an unknown attribute of
the struct's name, as a call written through the struct's name,
$`S.m(r, \ldots)`, names a method that the struct does not declare. `len` has no signature, since it takes a list or an
array of any type, or an $`\mathsf{Int}`. $`p.m(e^*)` calls a method of the type of $`p`: one of
a list's methods, or a method of a struct, whose `self` takes $`p`; a
method of a struct with no parameter at all is rejected. Every type that
can be copied has `copy`, which takes `self` `read` and nothing else: a
list and an array whatever their elements, $`\mathsf{Int}`, $`\mathsf{Bool}`
and a struct that declares no method and no field of that name.
$`p.\mathtt{copy}()` reads as a copy, so a call of the method has
arguments, which validation reports as `arityMismatch` once it has typed
them, as Mojo does. A struct that cannot be copied has no
`copy`: `notCopyable`. An array has no other methods, nor does any other
type: a method that the type lacks, and `copy` on `None`, is an unknown
attribute of the type, as a missing field is, named with the type's name.
Inference, validation and the destruction of values all read the signatures of calls
here.
:::


:::readable MojoGrimoire.Check.seqElem MojoGrimoire.Check.seqMethod MojoGrimoire.Check.seqMethodSig
*Definition: the comparison methods a sequence has.* An array has the six
comparisons `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and `__ne__`,
and a list `__eq__` and `__ne__`, when its element type is one that the
specification compares: $`\mathsf{Int}`, $`\mathsf{Bool}`, `None`, or
arrays and lists of them. An element type that holds a struct is not yet
specified. Each of these methods takes its receiver and its operand by
reference, and gives a $`\mathsf{Bool}`.
:::


:::readable MojoGrimoire.Check.copySig
*Definition: the signature of copy.* The method `copy` of a value of type
$`t` takes its receiver `read` and gives a $`t`; it takes nothing else.
:::

:::readable MojoGrimoire.Check.builtinPrint
*Definition: the standard library's print.* `print(…)` on a line of its
own is the `print` statement when the program declares no struct and no
function named `print`, and no variable in scope has that name. A struct
or a function of that name hides it, as one named `range` hides `range`,
and inference makes the statement a call of it.
:::

:::readable MojoGrimoire.Check.builtinName
*Rule: a name of the prelude.* An assignment without `var` whose target is
a name of the standard library's prelude, with no variable in scope of
that name, assigns the library's declaration, which may not change. A
struct or a function of the program of that name hides it. Names used
while resolving signatures are a smaller list: the declarations treated
as builtins, rather than every immutable prelude target.
:::

:::readable MojoGrimoire.Check.builtinRange MojoGrimoire.Check.rangeParams
*Definition: the standard library's range.* A call of $`f` is the
standard library's `range` when $`f` is `range` and the program declares
no struct and no function of that name; validation also needs
that no variable in scope has it. It then takes one, two or three
$`\mathsf{Int}`s, each `read`: the end; the start and the end; or the
start, the end and the step. Called with no argument it is given one
parameter, and with more than three, three; validation rejects a wrong
number of arguments itself.
:::

:::readable MojoGrimoire.Check.copyingOf
*Definition: how a type is copied.* $`\mathsf{Int}`,
$`\mathsf{Bool}` and $`\mathsf{None}` are implicitly copyable, as in
Mojo; a struct is copied as it declares; a list or an array is copied only
explicitly, with `.copy()`, and only when its elements can be copied;
string literals, and $`?`, are never copied.
:::

:::readable MojoGrimoire.Check.validTy
*Definition: declarable types.* A parameter or a field may have the
type $`\mathsf{Int}`, $`\mathsf{Bool}`, a struct of the program, or a
list or an array of values of such a type, and no other. So may a
function's result, unless it is `None`, and the elements of a list or an
array type that a program writes.
:::

:::readable MojoGrimoire.Check.declarableTy
*Definition: the types of variables.* A variable may have a type that a
parameter may have, $`\mathsf{None}`, the type of a call that returns
nothing, or a list or an array of values of such a type, as Mojo
accepts; so may the elements of a literal. $`?`, a type that
inference could not find, is no such type.
:::

:::readable MojoGrimoire.Check.unknownTyName
*Definition: types that name no declaration.* A type names no declaration
when a struct name in it names no struct the program declares, itself or
through its lists and arrays at any depth. A name that a variable hides is
no such name: the type is then a hidden name, `valueAsType`.
:::

:::readable MojoGrimoire.Check.typeNameError
*Definition: the error of a name in a type.* A name in a type that is no
type of the program is `valueAsType` of the name when a variable hides it
there, and `unknownVariable` when it names a struct that the program does
not declare. Any other type has no such error.
:::

:::readable MojoGrimoire.Check.typeError
*Definition: the error of a type.* A parameter, a result or a variable
declared with a type that no value may have is rejected with
`valueAsType` of the name when a variable hides a name in the type, with
`unknownVariable` when it names a struct that the program does not
declare, and with `invalidType` otherwise.
:::

:::readable MojoGrimoire.Check.elemBase
*Definition: element types.* The element type of a type $`t` is that of
its elements through any number of lists and arrays, or $`t` itself.
:::

:::readable MojoGrimoire.Check.throughList
*Definition: list edges.* A field of type $`t` holds the struct it reaches
through a list when some list wraps it, under any number of arrays and
lists.
:::

:::readable MojoGrimoire.Check.successors MojoGrimoire.Check.reach
*Definition: reachable structs.* A field leads to the struct of its
element type. The successors of a struct, through the fields whose type
satisfies a predicate, are the structs that those fields lead to. The
structs reached from a set within $`n` steps are the set and, step by
step, the successors of the structs added by the last step that were not
reached yet, until a step adds none. When the $`n` steps run out before
that, the search gives nothing, rather than the structs it has reached so
far.
:::

:::readable MojoGrimoire.Check.rejectedCycle (pin := MojoGrimoire.Check.elemBase) (pin := MojoGrimoire.Check.throughList) (pin := MojoGrimoire.Check.successors) (pin := MojoGrimoire.Check.reach)
*Definition: rejected cycles.* A field leads to the struct of its element
type, through a list when some list wraps it. A cycle of fields none of
which is through a list is rejected: a struct that holds itself, directly
or through arrays, has no finite layout. A cycle with a field through a
list is accepted, whatever its other fields, since the list keeps it
finite, which Appendix A lists as a divergence. A
field of the struct $`S` that is not through a list is rejected when it
leads back to $`S` along fields none of which is through a list. Each
step of the search adds a struct of the program not reached yet, except
perhaps the last, which adds only names that the program does not
declare, so the search ends within one step more than the program has
structs. A search that runs out of steps rejects the field, so the check
never accepts a field it has not searched to the end.
:::

:::readable MojoGrimoire.Check.byValueIn MojoGrimoire.Check.passedByValue
*Definition: places passed by value.* A value of type $`t` is used by
value when $`t` is $`\mathsf{Int}`, $`\mathsf{Bool}` or
$`\mathsf{None}`, or a struct that declares `TrivialRegisterPassable`
(`byValueIn`): Mojo copies it where it would otherwise use its location,
and does not move it with $`p\,\hat{}`. A place passed to a `var`
parameter, or a value used by value passed to a `read` one, is passed by
value. Any other place is passed by reference.
:::

:::readable MojoGrimoire.Check.consumedReceiver
*Definition: consumed receivers.* A method call whose receiver is
$`q\,\hat{}` consumes $`q` when the method's `self` is `var`: Mojo
transfers $`q` into it. Any other receiver is passed by its convention.
:::

```pins
MojoGrimoire.Check.findStruct 869460393663890139

MojoGrimoire.Check.findFun 16270698893180978876

MojoGrimoire.Check.fieldTy 7427886314054582242

MojoGrimoire.Check.findMethod 3480572130732337297

MojoGrimoire.Check.declaresDestructor 17886954654791450062

MojoGrimoire.Check.fieldOf 15484684401420855043

MojoGrimoire.Check.fieldNames 2855259848421635837

MojoGrimoire.Check.Signature 2300470404853162033

MojoGrimoire.Check.Signature.allParams 4206249027805521377

MojoGrimoire.Check.funSig 13400757527487105515

MojoGrimoire.Check.listMethod 1574394717472103448

MojoGrimoire.Check.typeName 2691527890258549914

MojoGrimoire.Check.asCallee 1101732593297696181

MojoGrimoire.Check.findCallee 3746906990843329930

MojoGrimoire.Check.lateGetter 42637902341149441

MojoGrimoire.Check.crashFieldTy 11681332380103729411

MojoGrimoire.Check.repeatsFieldwise 4530826872049176279

MojoGrimoire.Check.repeatedFieldwise 2389014794252075317

MojoGrimoire.Check.callSig 16345580563377610981

MojoGrimoire.Check.methodSig 18018076810225533240

MojoGrimoire.Check.seqElem 18068182914413927999

MojoGrimoire.Check.seqMethod 2765478685179083359

MojoGrimoire.Check.seqMethodSig 13330448709104539999

MojoGrimoire.Check.copySig 2490878541917124696

MojoGrimoire.Check.builtinPrint 4224650480880936574

MojoGrimoire.Check.builtinName 1574437146624738062

MojoGrimoire.Check.builtinRange 3852222911445177486

MojoGrimoire.Check.rangeParams 13639151940936900013

MojoGrimoire.Check.copyingOf 4929797041010489604

MojoGrimoire.Check.validTy 8576897572564801312

MojoGrimoire.Check.declarableTy 9281051138973713621

MojoGrimoire.Check.unknownTyName 6327621965806157060

MojoGrimoire.Check.typeNameError 156741063921407353

MojoGrimoire.Check.typeError 3851967465479419414

MojoGrimoire.Check.elemBase 16519205532748788881

MojoGrimoire.Check.throughList 10906708178436627416

MojoGrimoire.Check.successors 6512508527907147945

MojoGrimoire.Check.reach 7734072837559769329

MojoGrimoire.Check.rejectedCycle 9120252780590850420

MojoGrimoire.Check.byValueIn 1915493493123431187

MojoGrimoire.Check.passedByValue 12675326339458734138

MojoGrimoire.Check.consumedReceiver 13953732742011056348
```
