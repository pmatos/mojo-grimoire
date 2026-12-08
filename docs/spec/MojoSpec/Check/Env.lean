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

:::moduleDocs (fingerprint := "14291224633140713584")
:::

What validation looks up in a program: its structs and functions, the
fields and methods of a struct, the signature of each call and method call,
how the values of a type are copied and destroyed, and which of them
`print` can write. Inference, validation and the destruction of values all
read the signatures of calls here.

:::readable MojoGrimoire.Check.findStruct MojoGrimoire.Check.findFun MojoGrimoire.Check.fieldTy MojoGrimoire.Check.findMethod MojoGrimoire.Check.declaresDestructor MojoGrimoire.Check.fieldOf MojoGrimoire.Check.fieldNames (fingerprint := "18310290063003475534")
*Definition: lookups.* Validation finds a struct or a function of the
program by its name, the first one declared with that name, and a field or
method of a struct by its name. A struct declares a destructor if it has
a `__deinit__` or a method named `__del__`. `fieldOf` gives the type of the field
$`f` of a value of type $`t`. Only a struct has fields: when $`t` is
any other type, or a struct with no field $`f`, $`f` is an unknown
attribute of the type, named with the type's name; an unknown struct is
rejected as such. `fieldNames` gives the names of the fields of a struct
type, and none for any other type.
:::

:::readable MojoGrimoire.Check.Signature MojoGrimoire.Check.Signature.allParams MojoGrimoire.Check.funSig (fingerprint := "16001441666545275462")
*Definition: signatures.* What a call needs to know of what it calls is
its signature: the parameter that takes a method's receiver, absent for a
function or a construction; its other parameters; its result; for a result
that is a reference, the parameters it points into; and whether the result
has a generic type, which Mojo builds in place whatever type it stands
for. A function's signature takes its parameters as they are declared; a
method's takes the first, `self`, as its receiver.
:::

:::readable MojoGrimoire.Check.listMethod (fingerprint := "1574394717472103448")
*Definition: the methods of a list.* A list of $`t` has two methods, which
take their list `mut` and depend on the number $`n` of arguments of the
call: `append` takes one `var` argument of type $`t` and gives
$`\mathsf{None}`, and `pop` gives a $`t`, a generic result. With
$`n = 0`, `pop` takes no argument; with any other $`n`, it takes one
`read` argument `i` of type $`\mathsf{Int}`, so that a call with two
arguments is an arity mismatch.
:::

:::readable MojoGrimoire.Check.typeName (fingerprint := "2691527890258549914")
*Definition: type names.* The name of a type, as Mojo writes it without
its parameters, names the type in an error about its methods or about
the elements of a list literal of that type.
:::

:::readable MojoGrimoire.Check.asCallee MojoGrimoire.Check.findCallee (fingerprint := "14517043357936422800")
*Definition: the function a call runs.* A call of $`f` runs the function
$`f`, or, when $`f` is a method callee $`S.m`, the method $`m` of the
struct $`S` as a function, its receiver its first argument; a reflected
callee $`{\sim}S.m` swaps its first two parameters, so that the
reflected operator's operands, evaluated left to right, bind the right
one to `self`.
:::

:::readable MojoGrimoire.Check.lateGetter (fingerprint := "42637902341149441")
*Definition: subscripts read late.* A call of $`S.\mathtt{\_\_getitem\_\_}`
that inference makes of a subscript $`p[i]` is read late when $`S` also
declares `__setitem__`: the subscript is then a place of its own, which
Mojo reads, as it reads a place operand, once every operand of its
operation is evaluated, when it calls the getter. With no setter the
subscript is a value, and the getter is called in order.
:::

:::readable MojoGrimoire.Check.callSig MojoGrimoire.Check.methodSig (fingerprint := "10640895605431309426")
*Definition: the signature of a call.* $`f(e^*)` constructs the struct
$`f`, when the program declares one, with the parameters of its `__init__`
after `self`, or with one `var` parameter per field if it is
`@fieldwise_init`, and is rejected if it has neither; otherwise it calls
the function $`f`, or the method that the callee $`f` names, with its
receiver as its first argument. A method callee whose struct lacks the
method is `missingMethod`: inference makes one only of $`p \mathrel{+}= e`
on a struct that lacks `__iadd__`. `len` has no signature, since it takes a list or an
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

:::readable MojoGrimoire.Check.crashFieldTy MojoGrimoire.Check.repeatsFieldwise MojoGrimoire.Check.repeatedFieldwise (fingerprint := "12037886057220686225")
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
the last or one before it, does.
:::

:::readable MojoGrimoire.Check.copySig (fingerprint := "2490878541917124696")
*Definition: the signature of copy.* The method `copy` of a value of type
$`t` takes its receiver `read` and gives a $`t`; it takes nothing else.
:::

:::readable MojoGrimoire.Check.builtinPrint (fingerprint := "4224650480880936574")
*Definition: the standard library's print.* `print(…)` on a line of its
own is the `print` statement when the program declares no struct and no
function named `print`, and no variable in scope has that name. A struct
or a function of that name hides it, as one named `range` hides `range`,
and inference makes the statement a call of it.
:::

:::readable MojoGrimoire.Check.printable (fingerprint := "7408151263249838034")
*Definition: printable types.* A value that `print` can write is an
$`\mathsf{Int}`, a $`\mathsf{Bool}`, or a list or an array of values that
`print` can write, nested ones included. A string literal is written as it
is, and no other type has a text that `print` writes.
:::

:::readable MojoGrimoire.Check.preludeNames MojoGrimoire.Check.builtinName MojoGrimoire.Check.resolutionPreludeNames (fingerprint := "7028807663104520018")
*Definition: names of the prelude.* An assignment without `var` whose
target is a name of the standard library's prelude, with no variable in
scope of that name, assigns the library's declaration, which may not
change: Mojo reports "expression must be mutable". The names are those the
model knows, the functions `len`, `print` and `range`, the types `Int`,
`Bool`, `None`, `NoneType` and `Array`, and the traits `Copyable`, `Movable`,
`ImplicitlyCopyable` and `TrivialRegisterPassable`; the functions `abs`,
`min`, `max` and `pow`; `StringLiteral` and `Writable`; and the types,
traits and functions `Dict`, `Optional`, `Float64`, `UInt`, `Tuple`, `Span`,
`Error`, `Some`, `Equatable`, `Hashable`, `ord`, `chr`, `hash`, `swap`,
`repr`, `reversed`, `enumerate`, `zip` and `input`. The names `Set`,
`Stringable`, `isinstance` and `sum` are not prelude declarations, so their
assignments keep `unknownVariable`, as does `String`, which is outside the
subset. A struct or a function of the program of that name hides
it: an assignment to a function of the program is outside the subset, and one
to a struct of the program is `unknownVariable`. `List` reads as a type, so
`List = e` is too. Names used while resolving signatures are a smaller list:
the declarations Mojo treats as builtins, rather than every immutable prelude
target. A name of no declaration is Mojo's "implicit declaration",
which has no class.
:::

:::readable MojoGrimoire.Check.builtinRange MojoGrimoire.Check.rangeParams (fingerprint := "14051305228411214064")
*Definition: the standard library's range.* A call of $`f` is the
standard library's `range` when $`f` is `range` and the program declares
no struct and no function of that name; validation also needs
that no variable in scope has it. It then takes one, two or three
$`\mathsf{Int}`s, each `read`: the end; the start and the end; or the
start, the end and the step. Called with no argument it is given one
parameter, and with more than three, three; validation rejects a wrong
number of arguments itself.
:::

:::readable MojoGrimoire.Check.copyingOf (fingerprint := "4929797041010489604")
*Definition: how a type is copied.* $`\mathsf{Int}`,
$`\mathsf{Bool}` and $`\mathsf{None}` are implicitly copyable, as in
Mojo; a struct is copied as it declares; a list or an array is copied only
explicitly, with `.copy()`, and only when its elements can be copied;
string literals, and $`?`, are never copied.
:::

:::readable MojoGrimoire.Check.validTy (fingerprint := "8576897572564801312")
*Definition: declarable types.* A parameter or a field may have the
type $`\mathsf{Int}`, $`\mathsf{Bool}`, a struct of the program, or a
list or an array of values of such a type, and no other. So may a
function's result, unless it is `None`, and the elements of a list or an
array type that a program writes.
:::

:::readable MojoGrimoire.Check.declarableTy (fingerprint := "9281051138973713621")
*Definition: the types of variables.* A variable may have a type that a
parameter may have, $`\mathsf{None}`, the type of a call that returns
nothing, or a list or an array of values of such a type, as Mojo
accepts; so may the elements of a literal. $`?`, a type that
inference could not find, is no such type.
:::

:::readable MojoGrimoire.Check.unknownTyName (fingerprint := "6327621965806157060")
*Definition: types that name no declaration.* A type names no declaration
when a struct name in it names no struct the program declares, itself or
through its lists and arrays at any depth. A name that a variable hides is
no such name: the type is then a hidden name, `valueAsType`.
:::

:::readable MojoGrimoire.Check.typeNameError (fingerprint := "156741063921407353")
*Definition: the error of a name in a type.* A name in a type that is no
type of the program is `valueAsType` of the name when a variable hides it
there, and `unknownVariable` when it names a struct that the program does
not declare. Any other type has no such error.
:::

:::readable MojoGrimoire.Check.typeError (fingerprint := "3851967465479419414")
*Definition: the error of a type.* A parameter, a result or a variable
declared with a type that no value may have is rejected with
`valueAsType` of the name when a variable hides a name in the type, with
`unknownVariable` when it names a struct that the program does not
declare, and with `invalidType` otherwise.
:::

:::readable MojoGrimoire.Check.elemBase (fingerprint := "16519205532748788881")
*Definition: element types.* The element type of a type $`t` is that of
its elements through any number of lists and arrays, or $`t` itself.
:::

:::readable MojoGrimoire.Check.throughList (fingerprint := "10906708178436627416")
*Definition: list edges.* A field of type $`t` holds the struct it reaches
through a list when some list wraps it, under any number of arrays and
lists.
:::

:::readable MojoGrimoire.Check.successors MojoGrimoire.Check.reach (fingerprint := "16087595881105484799")
*Definition: reachable structs.* A field leads to the struct of its
element type. The successors of a struct, through the fields whose type
satisfies a predicate, are the structs that those fields lead to. The
structs reached from a set within $`n` steps are the set and, step by
step, the successors of the structs added by the last step that were not
reached yet, until a step adds none. When the $`n` steps run out before
that, the search gives nothing, rather than the structs it has reached so
far.
:::

:::readable MojoGrimoire.Check.rejectedCycle (pin := MojoGrimoire.Check.elemBase) (pin := MojoGrimoire.Check.throughList) (pin := MojoGrimoire.Check.successors) (pin := MojoGrimoire.Check.reach) (fingerprint := "904218914950695413")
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

:::readable MojoGrimoire.Check.byValueIn MojoGrimoire.Check.passedByValue (fingerprint := "12253138365674073150")
*Definition: places passed by value.* A value of type $`t` is used by
value when $`t` is $`\mathsf{Int}`, $`\mathsf{Bool}` or
$`\mathsf{None}`, or a struct that declares `TrivialRegisterPassable`
(`byValueIn`): Mojo copies it where it would otherwise use its location,
and does not move it with $`p\,\hat{}`. A place passed to a `var`
parameter, or a value used by value passed to a `read` one, is passed by
value. Any other place is passed by reference.
:::

:::readable MojoGrimoire.Check.consumedReceiver (fingerprint := "13953732742011056348")
*Definition: consumed receivers.* A method call whose receiver is
$`q\,\hat{}` consumes $`q` when the method's `self` is `var`: Mojo
transfers $`q` into it. Any other receiver is passed by its convention.
:::
