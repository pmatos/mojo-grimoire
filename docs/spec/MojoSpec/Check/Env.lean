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
receiver as its first argument. A call of an undeclared name is
`unknownVariable`, as a read of that name would be. The built-in
`len` and `print` have their own rules, with no declared signature.
A method callee whose struct does not
declare the method is `missingMethod` for the in-place method of
$`p \mathrel{+}= e` on a struct that lacks `__iadd__`, and otherwise, as
a call written through the struct's name, $`S.m(r, \ldots)`, the error
of a member called on that name. A call
of an overloaded function that no declaration fits, `f$?`, is no
matching function, and a call of an overloaded method that none fits,
`m$?`, is no matching method; a call of either that two declarations
fit equally well, `f$!` or `m$!`, is ambiguous (`ambiguousCall`).
$`p.m(e^*)` calls a method of the type of $`p`: one of
a list's or an array's methods, or a method of a struct, whose `self` takes $`p`; a
method of a struct with no parameter at all is rejected. When a list's
elements cannot be copied, `resize` with a fill value and `extend`
with an array have no matching method. Neither does a strided slice, read or assigned. Every type that
can be copied has `copy`, which takes `self` `read` and nothing else: a
list and an array whatever their elements, $`\mathsf{Int}`, $`\mathsf{Bool}`
and a struct that declares no method and no field of that name.
$`p.\mathtt{copy}()` reads as a copy, so a call of the method has
arguments, which validation reports as `arityMismatch` once it has typed
them, as Mojo does. A struct that cannot be copied has no
`copy`: `notCopyable`. An array has its comparisons beside its own
methods, and no other type has more: a method that the type lacks, and `copy` on `None`, is an unknown
attribute of the type, as a missing field is, named with the type's name.
Inference, validation and the destruction of values all read the signatures of calls
here.
:::

:::readable MojoGrimoire.Check.equatable MojoGrimoire.Check.searchMisfit MojoGrimoire.Check.fieldEquality
*Equality of fields and elements.* `Int` and `Bool` conform to `Equatable`.
A struct conforms if it declares `Equatable` or `Comparable`. A list or an
array conforms if its element type does. A search for an element whose
type lacks this conformance gives `violatedConstraint`. The internal
operation `fieldEquality` compares the fields of a pair of struct values.
It takes the two values by reference and gives a Boolean.
:::

:::readable MojoGrimoire.Check.operatorNoMatch MojoGrimoire.Check.failedOperator
*Failure to select an overload.* If no overload fits a comparison
operator, the method name is preserved and the diagnostic is
`noMatchingMethod`. A static call through the struct name reports a
function mismatch instead.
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
through its lists and arrays at any depth. A variable that hides a
name in a type gives its own error first (`hiddenTypeError`).
:::

:::readable MojoGrimoire.Check.hiddenTypeError MojoGrimoire.Check.typeNameError
*Definition: the error of a name in a type.* A variable used as a type
is `valueAsType`. Brackets on a variable named `List` or `Array` are
a subscript. Its error is the error of the type at this position.
A type as an index of an `Int` is `typeMismatch`, and two arguments
to its getter are `arityMismatch`. A list or array has no matching
getter for a type argument. A value with no subscript is `notAList`,
and one with a setter alone lacks the getter. A subscript yielding
an `Int` used as a callee lacks `__call__`. A name of a struct the
program does not declare is `unknownVariable`. Any other type has
no such error.
:::

:::readable MojoGrimoire.Check.typeError
*Definition: the error of a type.* A parameter, a result or a variable
declared with a type that no value may have is rejected with
the error of its name if it has one (`typeNameError`), and with
`invalidType` otherwise.
:::

:::readable MojoGrimoire.Check.elemBase
*Definition: element types.* The element type of a type $`t` is that of
its elements through any number of lists and arrays, or $`t` itself.
:::

:::readable MojoGrimoire.Check.byValueIn MojoGrimoire.Check.passedByValue
*Definition: places passed by value.* A value of type $`t` is used by
value when $`t` is $`\mathsf{Int}`, $`\mathsf{Bool}` or
$`\mathsf{None}`, or a struct that declares `TrivialRegisterPassable`
(`byValueIn`): Mojo copies it where it would otherwise use its location,
and does not move it with $`p\,\hat{}`. A place passed to a `var` or
`deinit` parameter, or a value used by value passed to a `read` one, is
passed by value. Any other place is passed by reference.
:::

:::readable MojoGrimoire.Check.consumedReceiver
*Definition: consumed receivers.* A method call whose receiver is
$`q\,\hat{}` consumes $`q` when the method's `self` is `var` or
`deinit`: Mojo transfers $`q` into it. Any other receiver is passed by
its convention.
:::

:::readable MojoGrimoire.Check.implicitMembers MojoGrimoire.Check.hasMember
*Definition: the members of a struct.* A struct has its fields, its
methods, and members that it does not declare: `__init__`, `__deinit__`,
`__del__is_trivial` and `__move_ctor_is_trivial` for every struct; `copy`
and `__copy_ctor_is_trivial` when its values can be copied; `__eq__` and
`__ne__` with `Equatable`, those and `__le__`, `__gt__` and `__ge__` with
`Comparable`, those two and `__hash__` with `KeyElement`; `__hash__` with
`Hashable`; `__isnot__` with `Identifiable`; `write_to` and
`write_repr_to` with `Writable`; and `write` with `Writer`. `__del__` is
never a member, even when the struct declares it as its destructor.
:::

:::readable MojoGrimoire.Check.lackedMember MojoGrimoire.Check.memberCallError
*Rule: a member used on a struct's name.* A member $`m` that the struct
$`S` lacks is an unknown attribute of $`S`, and `copy` is `notCopyable`.
A call of a field, $`S.f(e^*)`, is `unknownVariable` of $`S`, as other
uses of a field with no value of the struct are. A call of a member that
$`S` has and does not declare is an unknown attribute.
:::

```pins
MojoGrimoire.Check.findStruct 869460393663890139

MojoGrimoire.Check.findFun 16270698893180978876

MojoGrimoire.Check.fieldTy 7427886314054582242

MojoGrimoire.Check.findMethod 3480572130732337297

MojoGrimoire.Check.declaresDestructor 17886954654791450062

MojoGrimoire.Check.fieldOf 15484684401420855043

MojoGrimoire.Check.fieldNames 2855259848421635837

MojoGrimoire.Check.typeName 2691527890258549914

MojoGrimoire.Check.asCallee 1101732593297696181

MojoGrimoire.Check.findCallee 3746906990843329930

MojoGrimoire.Check.lateGetter 42637902341149441

MojoGrimoire.Check.crashFieldTy 11681332380103729411

MojoGrimoire.Check.repeatsFieldwise 4530826872049176279

MojoGrimoire.Check.repeatedFieldwise 2389014794252075317

MojoGrimoire.Check.callSig 2681176385245481123

MojoGrimoire.Check.methodSig 10994601661104862651

MojoGrimoire.Check.copySig 2490878541917124696

MojoGrimoire.Check.builtinPrint 4224650480880936574

MojoGrimoire.Check.builtinName 1574437146624738062

MojoGrimoire.Check.builtinRange 3852222911445177486

MojoGrimoire.Check.rangeParams 13639151940936900013

MojoGrimoire.Check.copyingOf 4929797041010489604

MojoGrimoire.Check.validTy 8576897572564801312

MojoGrimoire.Check.declarableTy 9281051138973713621

MojoGrimoire.Check.unknownTyName 6327621965806157060

MojoGrimoire.Check.typeNameError 9842068396554259462

MojoGrimoire.Check.typeError 3851967465479419414

MojoGrimoire.Check.elemBase 7649942656210883174

MojoGrimoire.Check.byValueIn 1915493493123431187

MojoGrimoire.Check.passedByValue 1577395880473181318

MojoGrimoire.Check.consumedReceiver 3853077175101157854

MojoGrimoire.Check.equatable 15108442756667251343

MojoGrimoire.Check.searchMisfit 6282448772241451790

MojoGrimoire.Check.fieldEquality 6402555823403147589

MojoGrimoire.Check.operatorNoMatch 14113842280271243426

MojoGrimoire.Check.failedOperator 5481739824526496766

MojoGrimoire.Check.hiddenTypeError 6453157285409365078

MojoGrimoire.Check.implicitMembers 17182946750085067152

MojoGrimoire.Check.hasMember 16817580416946421624

MojoGrimoire.Check.lackedMember 7853473889590277913

MojoGrimoire.Check.memberCallError 5741964707538953742
```
