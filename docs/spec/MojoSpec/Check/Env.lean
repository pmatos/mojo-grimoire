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

:::readable MojoGrimoire.Check.findFun MojoGrimoire.Check.fieldTy MojoGrimoire.Check.findMethod MojoGrimoire.Check.declaresDestructor MojoGrimoire.Check.fieldOf MojoGrimoire.Check.fieldNames
*Definition: lookups.* A function name selects the first function of that name.
A field or method name selects the corresponding member of a struct. A struct declares a destructor if it
declares `__deinit__` or its older name `__del__`. `fieldOf` gives the type of the field
$`f` of a value of type $`t`. A list has one accessible field, the
`Int` named `_len`. A struct has its declared fields. Any other field
is an unknown attribute of its type. An unknown struct is
rejected as such. `fieldNames` gives the names of the fields of a struct
type, and none for any other type.
:::

:::readable MojoGrimoire.Check.typeName
*Definition: type names.* The name of a type, as Mojo writes it without
its parameters, names the type in an error about its methods or about
the elements of a list literal of that type. A function type's name is
`def`.
:::

:::readable MojoGrimoire.Check.asCallee MojoGrimoire.Check.findCallee
*Definition: the function a call runs.* A call of $`f` runs the function
$`f`, or, when $`f` is a method callee $`S.m`, the method $`m` of the
struct $`S` as a function, its receiver its first argument; a reflected
callee $`{\sim}S.m` swaps its first two inputs. The operands evaluate
from left to right, with the right one bound to `self`. An `out` result
stays in its declared position and takes no operand.
:::

:::readable MojoGrimoire.Check.lateGetter
*Definition: subscripts read late.* A call of $`S.\mathtt{\_\_getitem\_\_}`
that inference makes of a subscript $`p[i]` is read late when $`S` also
declares `__setitem__`: the subscript is then a place of its own, which
Mojo reads, as it reads a place operand, once every operand of its
operation is evaluated, when it calls the getter. With no setter the
subscript is a value, and the getter is called in order.
:::

:::readable MojoGrimoire.Check.repeatsFieldwise MojoGrimoire.Check.repeatedFieldwise
*Definition: a repeat of the fieldwise initializer.* An initializer of a
`@fieldwise_init` struct $`S` repeats the one that Mojo
synthesizes when it takes $`\mathsf{out}~\mathsf{self}` of type $`S`,
then one parameter per field, of the field's type, in the order of the
fields, whatever their names, and returns nothing, and each of those
parameters is `imm` or `var`, in any mix. Mojo takes any other initializer
as an overload of the synthesized one, `mut`, `var` beside `mut` and any
`ref` included. Appendix A lists the `mut` overloads whose fields are each
an $`\mathsf{Int}`, a $`\mathsf{Bool}` or `None` as a divergence. A struct
repeats it when it is `@fieldwise_init` and one of its initializers,
in declaration order, equals it.
:::

:::readable MojoGrimoire.Check.callSig MojoGrimoire.Check.methodSig (pin := MojoGrimoire.Check.StringOp.signature)
*Definition: the signature of a call.* $`f(e^*)` constructs the struct
$`f` when the program declares one. The selected initializer takes the
parameters of `__init__` after `self` or, for fieldwise construction, one
`var` parameter per field. Both return the declared struct type. Without
either initializer the construction is rejected; a trait or the
archetype of a type parameter has none, and its construction is
`noMatchingInit`. Otherwise a call names
the function $`f`, or the method that the callee $`f` names, with its
receiver as its first argument. A method called through a trait's name,
$`K.m(x)`, is `unknownAttribute`: a trait is no value that has
attributes. A call of an instance of a generic
function that cannot exist has that instance's error (`instanceError`),
and a call of any other undeclared name is
`unknownVariable`, as a read of that name would be. The built-in
`len`, `range`, `iter`, `next`, `String` and `print` have their own rules,
with no declared signature. A String operation has a signature that
takes the receiver as its first argument, and an in-place operator of
$`\mathsf{Int}` the signature that `intInPlaceSig` gives.
A method callee whose struct does not
declare the method is `missingMethod` for the in-place method of
$`p \mathrel{+}= e` on a struct that lacks `__iadd__`, as is
$`p \mathrel{*}= e` on a String or a literal, and otherwise, as
a call written through the struct's name, $`S.m(r, \ldots)`, the error
of a member called on that name. A call
of an overloaded function that no declaration fits, `f$?`, is no
matching function, and a call of an overloaded method that none fits,
`m$?`, is no matching method; a call of either that two declarations
fit equally well, `f$!` or `m$!`, is ambiguous (`ambiguousCall`).
For a construction, a failed match names the struct and a tie names
`__init__`.
$`p.m(e^*)` calls a method of the type of $`p`: one of
a list's, a range's or an array's methods, or a method of a struct,
whose `self` takes $`p`. A method of a struct with no parameter at all
is rejected. When a list's
elements cannot be copied, `resize` with a fill value and `extend`
with an array have no matching method. Neither does a strided slice, read or assigned. The method
`copy` takes `self` `read` and nothing else. Lists and arrays have it
whatever their element type, as do $`\mathsf{Int}`, $`\mathsf{Bool}`, `String`
and a copyable struct that declares no member of that name.
$`p.\mathtt{copy}()` reads as a copy, so a call of the method has
arguments, which validation reports as `arityMismatch` once it has typed
them, as Mojo does. A struct that cannot be copied has no
`copy`: `notCopyable`. An array has its comparisons beside its own
methods. A method that the type lacks, and `copy` on `None` or a
function value, is an unknown
attribute of the type, as a missing field is, named with the type's name.
Inference, validation and the destruction of values all read the signatures of calls
here.
:::

:::readable MojoGrimoire.Check.equatable MojoGrimoire.Check.fieldEquality
*Equality of fields and elements.* `Int`, `Bool` and `String` conform to `Equatable`.
A function value does not. A struct conforms if it declares `Equatable` or `Comparable`. A list or an
array conforms if its element type does. The internal
operation `fieldEquality` compares the fields of a pair of struct values.
It takes the two values by reference and gives a Boolean.
:::

:::readable MojoGrimoire.Check.operatorNoMatch MojoGrimoire.Check.failedOperator
*Failure to select an overload.* If no overload fits a comparison
operator, the method name is preserved and the diagnostic is
`noMatchingMethod`. A static call through the struct name reports a
function mismatch instead.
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

:::readable MojoGrimoire.Check.builtinRange (pin := MojoGrimoire.Check.rangeParams)
*Definition: the standard library's range.* A call of $`f` is the
standard library's `range` when $`f` is `range` and the program declares
no struct and no function of that name; validation also needs
that no variable in scope has it. It then takes one, two or three
$`\mathsf{Int}`s, each `read`: the end; the start and the end; or the
start, the end and the step. Called with no argument it is given one
parameter, and with more than three, three; validation rejects a wrong
number of arguments itself.
:::

:::readable MojoGrimoire.Check.builtinIteration MojoGrimoire.Check.iterationResult MojoGrimoire.Check.iterationMisfit (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Iterator results.* A variable, function or struct named `iter` or
`next` hides the corresponding library function. Applied to a range,
the library's `iter` gives a range of the same type and `next` gives
an element of that range's scalar type. An integer, a Boolean
and `None` fit neither function.
:::

:::readable MojoGrimoire.Check.declaredResult
*Result of an ordinary call.* A resolved signature supplies the type of
the result. The built-in `len` gives an `Int` without a declaration.
The result of `range` depends on the bounds supplied to it. The
prelude `String` constructor gives a String.
:::

:::readable MojoGrimoire.Check.copyingOf
*Definition: how a type is copied.* $`\mathsf{Int}`,
$`\mathsf{Bool}`, `String`, string literals, $`\mathsf{None}`, the built-in `Error`, range types and
function types and borrowed list iterators are implicitly
copyable. A consuming iterator cannot be copied. Otherwise, a struct is copied as it declares; a list or an array is copied only
explicitly, with `.copy()`, and only when its elements can be copied;
$`?` is never copied.
:::

:::readable MojoGrimoire.Check.validTy MojoGrimoire.Check.validParams
*Definition: declarable types.* A parameter or a field may have the
type $`\mathsf{Int}`, $`\mathsf{Bool}`, `String`, the built-in `Error`, a struct of the program, a
trait, of the program or the prelude, a
list or an array of values of such a type but a trait, or a function type whose
unnamed parameters precede its named ones, whose named parameters
have distinct names, whose parameters have such types
and whose result is one or $`\mathsf{None}`,
and no other. The same holds for a function's result, unless it is
`None`, and for the elements of a list or an array type that a program
writes. A trait is accepted as a type, but no value converts to it, so
a function whose result is a trait cannot return. Range types and the types of quoted literals are available by
inference.
:::

:::readable MojoGrimoire.Check.declarableTy
*Definition: the types of variables.* A variable may have a type that a
parameter may have, $`\mathsf{None}`, the type of a call that returns
nothing, or a list or an array of values of such a type, as Mojo
accepts; so may the elements of a literal. $`?`, a type that
inference could not find, is no such type.
:::

:::readable MojoGrimoire.Check.elemBase
*Definition: element types.* The element type of a type $`t` is that of
its elements through any number of lists and arrays, or $`t` itself.
:::

:::readable MojoGrimoire.Check.byValueIn MojoGrimoire.Check.passedByValue
*Definition: places passed by value.* A value of type $`t` is used by
value when $`t` is $`\mathsf{Int}`, $`\mathsf{Bool}`, $`\mathsf{None}`,
a thin function type, a range, or a struct that declares `TrivialRegisterPassable`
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
`__unsafe_is_trivially_deinitable` and `__unsafe_is_trivially_movable` for every struct; `copy`
and `__unsafe_is_trivially_copyable` when its values can be copied; `__eq__` and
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
MojoGrimoire.Check.rangeMethod 6985041296482454891

MojoGrimoire.Check.rangeMethodBuilder 13162397205006623860

MojoGrimoire.Check.iterationMisfit 12904154991161356543

MojoGrimoire.Check.iterationResult 8210781129244449919

MojoGrimoire.Check.builtinIteration 8364736684392711597

MojoGrimoire.Check.declaredResult 15085948307730834526

MojoGrimoire.Check.findFun 16270698893180978876

MojoGrimoire.Check.fieldTy 7427886314054582242

MojoGrimoire.Check.findMethod 3480572130732337297

MojoGrimoire.Check.declaresDestructor 17886954654791450062

MojoGrimoire.Check.fieldOf 18412984913372423265

MojoGrimoire.Check.fieldNames 6517064084554558420

MojoGrimoire.Check.typeName 6643147020984015051

MojoGrimoire.Check.asCallee 5897520497693377725

MojoGrimoire.Check.findCallee 3746906990843329930

MojoGrimoire.Check.lateGetter 15992948972525267864

MojoGrimoire.Check.repeatsFieldwise 7712342705215027492

MojoGrimoire.Check.repeatedFieldwise 2389014794252075317

MojoGrimoire.Check.callSig 16138175970803805932

MojoGrimoire.Check.methodSig 811313271238555794

MojoGrimoire.Check.builtinPrint 4224650480880936574

MojoGrimoire.Check.builtinName 1574437146624738062

MojoGrimoire.Check.builtinRange 3852222911445177486

MojoGrimoire.Check.rangeParams 13639151940936900013

MojoGrimoire.Check.copyingOf 4491991722204643641

MojoGrimoire.Check.validTy 759416627359068961

MojoGrimoire.Check.declarableTy 9281051138973713621

MojoGrimoire.Check.elemBase 4041904509994623543

MojoGrimoire.Check.byValueIn 2264567612624601118

MojoGrimoire.Check.passedByValue 1577395880473181318

MojoGrimoire.Check.consumedReceiver 17144924994766742651

MojoGrimoire.Check.equatable 4554920275060174624

MojoGrimoire.Check.fieldEquality 6402555823403147589

MojoGrimoire.Check.operatorNoMatch 14113842280271243426

MojoGrimoire.Check.failedOperator 5481739824526496766

MojoGrimoire.Check.implicitMembers 2982419655766321168

MojoGrimoire.Check.hasMember 16817580416946421624

MojoGrimoire.Check.lackedMember 7853473889590277913

MojoGrimoire.Check.memberCallError 5741964707538953742

MojoGrimoire.Check.validParams 13586021599146582437

MojoGrimoire.Check.StringOp.signature 5252504775443737315
```
