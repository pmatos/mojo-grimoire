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

:::readable MojoGrimoire.Check.fieldOf MojoGrimoire.Check.fieldNames
*Definition: the fields of a value.* `fieldOf` gives the type of the field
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
The type of a view is named `Span`, that of a view of a text `StringSpan`, and
that of a pointer `Pointer`.
:::

:::readable MojoGrimoire.Check.asCallee MojoGrimoire.Check.findCallee
*Definition: the function a call runs.* A call of $`f` runs the function
$`f`, or, when $`f` is a method callee $`S.m`, the method $`m` of the
struct $`S` as a function, its receiver its first argument; a reflected
callee $`{\sim}S.m` swaps its first two inputs. The operands evaluate
from left to right, with the right one bound to `self`. A callee with turns
sees its inputs in the order of the arguments. An `out` result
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

:::readable MojoGrimoire.Check.callSig MojoGrimoire.Check.methodSig (pin := MojoGrimoire.Check.StringOp.signature)
*Definition: the signature of a call.* $`f(e^*)` constructs the struct
$`f` when the program declares one. The selected initializer takes the
parameters of `__init__` after `self` or, for fieldwise construction, one
`var` parameter per field. Both return the declared struct type. Without
either initializer the construction is rejected; a trait or the
archetype of a type parameter has none, and its construction is
`noMatchingInit`, and so is a literal of a tuple, a set or a dictionary whose
elements give no type. An `in` whose right operand cannot be searched is `missingMethod`.
A chain of comparisons that give no one type passed by value is `typeMismatch`.
Otherwise a call names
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
a number the signature that `numInPlaceSig` gives. The operations on a hasher have
the signatures of `hashSig`, those on a table the ones of `tableSig`, those on
vectors the ones of `vectorSig`, the hidden functions of numbers those of
`numberSig`, and those on files, input and arguments those of `inputSig`. A
call that does not fit a function of the prelude with one
declaration has the signature of `unfitSig`. The step that names an element
which a loop made itself takes the value and gives it back.
A method callee whose struct does not
declare the method is `missingMethod` for the in-place method of
$`p \mathrel{+}= e` on a struct that lacks `__iadd__`, as is
$`p \mathrel{*}= e` on a String or a literal, and otherwise, as
a call written through the struct's name, $`S.m(r, \ldots)`, the error
of a member called on that name. A call
of an overloaded function that no declaration fits, `f$?`, is no
matching function, and a call of an overloaded method that none fits,
`m$?`, is no matching method; a call of either that two declarations
fit equally well, `f$!` or `m$!`, is ambiguous (`ambiguousCall`). A pattern or a
case that is wrong is the call of a name that says why, and has that error.
For a construction, a failed match names the struct and a tie names
`__init__`.
$`p.m(e^*)` calls a method of the type of $`p`: one of
a list's, a range's or an array's methods, or a method of a struct,
whose `self` takes $`p`. A method of a struct with no parameter at all
is rejected. When a list's
elements cannot be copied, `resize` with a fill value and `extend`
with an array have no matching method. Neither does a strided slice, read or assigned. The method
`copy` takes `self` `read` and nothing else. Lists and arrays have it
whatever their element type, as do numbers, $`\mathsf{Bool}`, `String`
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
A list operation whose elements lack what it needs is `violatedConstraint`,
or `unprovenConstraint` when they are of a type parameter.
An operand of `is` other than `None` is `noMatchingMethod` for an optional
value, and a left operand of any other type has no such operator,
`missingMethod`.
The methods of a pointer have the signatures that the section on them gives, and
`Pointer(to=p)` that of a method of `p` which gives the pointer.
:::

:::readable MojoGrimoire.Core.CaseFault.error
*Definition: the errors of patterns and cases.* A pattern that is none or fits
no value of the type is `invalidPattern`, a case or a field that the type lacks
`unknownAttribute`, a value written for the type of a pattern `valueAsType`, and an
unknown name there `invalidType`. A case with no type is `caseWithoutType`, and a
reference to a new value used by value `escapingReference`.
:::

:::readable MojoGrimoire.Check.equatable MojoGrimoire.Check.fieldEquality
*Equality of fields and elements.* The number types, `Bool` and `String` conform to `Equatable`.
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
numbers, each `read`: the end; the start and the end; or the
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
*Definition: how a type is copied.* Numbers,
$`\mathsf{Bool}`, `String`, string literals, $`\mathsf{None}`, the built-in `Error`, range types and
function types and borrowed list iterators are implicitly
copyable. A consuming iterator cannot be copied. Otherwise, a struct is copied as it declares; a list or an array is copied only
explicitly, with `.copy()`, and only when its elements can be copied;
$`?` is never copied.
:::

:::readable MojoGrimoire.Check.validTy MojoGrimoire.Check.validParams
*Definition: declarable types.* A parameter or a field may have the
type of a number, $`\mathsf{Bool}`, `String`, the built-in `Error`, a struct of the program, a
trait, of the program or the prelude, a
list or an array of values of such a type but a trait, or a function type whose
unnamed parameters precede its named ones, whose named parameters
have distinct names, whose parameters have such types
whose result is one or $`\mathsf{None}`, and whose `abi`, if any, names
conventions, and no other. The same holds for a function's result, unless it is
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

:::readable MojoGrimoire.Check.byValueIn MojoGrimoire.Check.passedByValue MojoGrimoire.Check.keptByTransfer
*Definition: places passed by value.* A value of type $`t` is used by
value when $`t` is $`\mathsf{Int}`, $`\mathsf{Bool}`, $`\mathsf{None}`,
a thin function type, a range, or a struct that declares `TrivialRegisterPassable`
(`byValueIn`): Mojo copies it where it would otherwise use its location,
and does not move it with $`p\,\hat{}`. A place passed to a `var` or
`deinit` parameter, or a value used by value passed to a `read` one, is
passed by value. Any other place is passed by reference.
A view is copied and never moved, so `p^` leaves the view in $`p` usable.
:::

:::readable MojoGrimoire.Check.consumedReceiver
*Definition: consumed receivers.* A method call whose receiver is
$`q\,\hat{}` consumes $`q` when the method's `self` is `var` or
`deinit`: Mojo transfers $`q` into it. Any other receiver is passed by
its convention.
:::

```pins
MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864

MojoGrimoire.Check.iterationMisfit 13558840212062395865

MojoGrimoire.Check.iterationResult 12211267176712237581

MojoGrimoire.Check.builtinIteration 14960901605216731727

MojoGrimoire.Check.declaredResult 12428125447265203069

MojoGrimoire.Check.fieldOf 5324369628345262979

MojoGrimoire.Check.fieldNames 6716451567080525843

MojoGrimoire.Check.typeName 4404053807430594616

MojoGrimoire.Check.asCallee 10398533134286054982

MojoGrimoire.Check.findCallee 1962455056942122304

MojoGrimoire.Check.lateGetter 9655625791494604006

MojoGrimoire.Check.callSig 12040314703672788342

MojoGrimoire.Check.methodSig 13364380705120332208

MojoGrimoire.Check.builtinPrint 5034768518519786675

MojoGrimoire.Check.builtinName 17728861036149340203

MojoGrimoire.Check.builtinRange 7744336694334978188

MojoGrimoire.Check.rangeParams 2093361510422822175

MojoGrimoire.Check.copyingOf 13673754321095276180

MojoGrimoire.Check.validTy 11495101596347875093

MojoGrimoire.Check.declarableTy 4606169402504399341

MojoGrimoire.Check.elemBase 7420372467220456614

MojoGrimoire.Check.byValueIn 5722922393089626728

MojoGrimoire.Check.passedByValue 13758453338398645254

MojoGrimoire.Check.consumedReceiver 11345334166942879245

MojoGrimoire.Check.equatable 8806868057305850712

MojoGrimoire.Check.fieldEquality 380827224997432843

MojoGrimoire.Check.operatorNoMatch 10172505016072624333

MojoGrimoire.Check.failedOperator 1040901672830759040

MojoGrimoire.Check.validParams 9299469407985828707

MojoGrimoire.Check.StringOp.signature 13651859797095699032

MojoGrimoire.Check.keptByTransfer 11712107525016448614

MojoGrimoire.Core.CaseFault.error 16421899882076073151
```
