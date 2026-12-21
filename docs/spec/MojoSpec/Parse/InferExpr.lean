import VersoManual
import MojoGrimoire.Parse.InferExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.InferExpr`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Type inference in expressions: readable blocks" =>

:::moduleDocs
:::

Type inference inside expressions, for `MojoGrimoire.Parse.Infer`.

Inference follows the program's declarations: the types of the
parameters, of the variables declared so far, of the fields of each
struct, and the signature of each call and method call. A variable takes the
type of its initial value, `None` for a call that returns nothing,
unless it declares one. A literal takes the type expected where it
stands: the declared type of its variable, the type of the place it is
assigned to, the function's result when it is returned, the parameter it
is passed to, or the element type of the literal or list that holds it.
A literal `[e]` of one `Int` element where an `Int` is expected is an
`Int`, the value of `e`, as Mojo's `SIMD` initializer from a list literal
makes it. Mojo reads it as it reads the operand `e`: a place in it
is read once every operand of the operation is evaluated, and destroyed
then. So inference puts `e` there, unless `e` is made only of
literals and operators: that literal stays, typed `Int`, since Mojo does
not compute an index that holds it when it compiles the program. Passed
`mut` or `ref`, the literal is a temporary, so it stays too
(`inferArg`), and a function that returns a reference expects no
`Int` of what it returns, which must be a place. A literal of any other
length where an `Int` is expected is typed `Int` too, and so is each of
its elements, as SIMD's initializer takes them; validation rejects it. An `Int`
is also expected by a list, array or `Int` index, and by either operand of an operator other
than `and` and `or` whose other operand is an `Int`, as Mojo reads it,
but for a literal on the left of a comparison or arithmetic operation
that holds a place whose value is not implicitly copyable and an element
that does not fit `Int`: it keeps its own type, so its copies come first. A literal
compared with an array or a list is expected to have
that operand's type, as the argument of its comparison method, when it
fits it (`MojoGrimoire.Check.literalFits`): on the right, of the left
operand, and on the left, of a right operand that is no literal and
whose comparison conforms, and beside a literal that has a type of its
own, such as `List[u]()`, of that type. A comparison with a literal that
holds a place whose value is not implicitly copyable keeps the
expectations that validation's fit gives it
(`MojoGrimoire.Check.keepsBefore`): such a literal on the left
that fits is converted, also beside `List[u]()`, and one on the right,
beside an operand that is no literal, that does not fit keeps no type. Beside a literal on the
left, whose type is an array, the right one is expected to have none
either way.
The right operand of `==` or `!=` whose left operand is a list is
expected to have the list's type unless it does not fit it, also when its
fit is not known. Where none is expected, it is an `Array[t, n]` of its `n` elements, with
the type `t` of the first, as in Mojo: inference gives that type to what
holds the literal, and leaves the literal's own type `unknown`, so that validation tells a literal that initializes an expected type from one that
takes the type of its elements. Passed to the built-in `len`, a
literal with no type expected is expected to have the type `Array[t, n]`
of its first element's type `t`, which this rule gives when that element
is such a literal, so that its other elements are converted to `t`, as
Mojo converts the literal to `len`'s parameter; an empty literal,
or one whose first element is, has none (`inferLenLiteral`). What
inference cannot find stays `unknown`, which validation rejects as a type
that may not be declared, once it has checked the initializer, whose own
error comes first.
`List[u](e₁, …, eₙ)` is a list of `u`; nothing is expected of its
arguments. With one argument, `e`, Mojo takes it by `ref`, which borrows
`p^`: inference gives it the place `transferred p`. A call of
`range` that the program does not declare expects an `Int` of each of its
arguments. A call of a name
that a variable in scope hides follows no signature and has no type: validation rejects it, once it has typed the arguments, unless the
variable's struct declares `__call__`. So does a method call `p.m(…)` of
a field `m`, when the receiver's struct has no method `m`: a field whose
struct declares `__call__` calls it, on the place `p.m`. `p.copy()`
is such a call when `p`'s struct has a field `copy`.

An operator, a subscript read or assigned, an in-place operator and a
call whose operand is a struct that declares the method become calls of
the method, as
`MojoGrimoire.Parse.Dispatch` decides; a literal operand is
inferred as an argument of the method's other parameter (`inferArg`,
`literalArg`), so that one passed `mut` or `ref` stays a temporary. `not`,
`and` and `or` convert a struct operand with its `__bool__`, and the
last two an `Int` or a list too (`toBool`), unless both operands of `and`
or `or` have the same such type, which the operator then gives.
Inference knows which
variables may not change, so that a method whose `mut` parameter an
operand cannot be passed to is not chosen: a `ref` binding may change
what it points to when its target, once inferred, may, such as a call of
a method that returns a reference through a `mut` parameter, or a place
of a variable that may change, also through `q^`, whose transfer has no
effect there, as validation's `refTarget` reads it. The value of an
assignment through a setter is read as it is evaluated (`eagerValue`).
A subscript of a user-defined struct passed `mut` or `ref`, bound with
`ref` or returned as a reference stays a place. A range subscript gives
an element by value in all these positions.

A bare `p^` in a comparison that borrows it, on Strings, arrays,
lists or a struct whose method takes it by `read` or `ref`,
is the place `transferred p`: Mojo warns that the transfer has no effect,
and `p` stays usable (`borrowedOperand`). One passed to a `var`
parameter stays a transfer, which moves the value. The prelude
operations `String`, `print` and `len` borrow a bare `p^` too. A mixed `and` or `or` borrows it on
the left even for a `var` or `deinit self`, which takes a copy. On the
right and under `not`, the call follows the convention of `self`.

Inference also gives `p^` its meaning when `p` is an `Int`, a `Bool` or
`None`.
Mojo does not move such a value: it warns that the transfer has no effect,
and uses the place `p`, which inference puts there. That
holds wherever `p` is, also an element of a list or an array, or a field of
one, which keeps its value. It also holds before a field or a method.
For example, if `x` is an `Int` parameter, `x^.copy()` copies `x` and
`x^.nope` is rejected: `Int` has no such field.




:::readable MojoGrimoire.Parse.inferPlace MojoGrimoire.Parse.inferExpr MojoGrimoire.Parse.inferArgs MojoGrimoire.Parse.inferArgsWith MojoGrimoire.Parse.inferArg MojoGrimoire.Parse.getterSubscript MojoGrimoire.Parse.inferLenArgs MojoGrimoire.Parse.inferLenLiteral MojoGrimoire.Parse.inferList (pin := MojoGrimoire.Parse.literalResult) (pin := MojoGrimoire.Parse.TyEnv.rangeResult) (pin := MojoGrimoire.Parse.TyEnv.methodResult) (pin := MojoGrimoire.Parse.TyEnv.iterationType) (pin := MojoGrimoire.Check.iterationResult) (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder) (pin := MojoGrimoire.Parse.TyEnv.rangeRead) (pin := MojoGrimoire.Parse.TyEnv.indexResult) (pin := MojoGrimoire.Parse.InferredPlace.read) (pin := MojoGrimoire.Parse.TyEnv.mutableAt) (pin := MojoGrimoire.Parse.TyEnv.mutableArgs) (pin := MojoGrimoire.Parse.TyEnv.collectionType) (pin := MojoGrimoire.Parse.TyEnv.stringConversion) (pin := MojoGrimoire.Parse.TyEnv.binary) (pin := MojoGrimoire.Parse.stringReceiver)
*Definition: the types of places and expressions.* A written collection
name is resolved before the arguments of its call. A variable named
`List` or `Array` takes the brackets as a subscript (`collectionType`).
A place supplied by a call has the result type of the call.
A String operation takes a computed receiver directly, including a
String returned by a function. Its signature determines the expected
types of the arguments. The prelude String constructor accepts writable
arguments and gives a stored String. A conversion of that value by
`Bool` or `Int` selects its truth or integer method.
A variable has its
declared type, a field the type its struct declares, and an element the
element type of its list, array or range, or $`\mathsf{Int}` for the element of
an $`\mathsf{Int}`, and $`p\,\hat{}` the type of $`p`. An index of a place
that is a literal of one element of a list is that element (`placeIndex`).
A literal has its own type, and
`p.copy()` the type of $`p`. Negation gives an $`\mathsf{Int}` and a
binary operator the type given in *Choosing a binary operation*.
Inversion `~x` of an
$`\mathsf{Int}` or a $`\mathsf{Bool}` borrows the operand, even `x^`,
and keeps its type. On a struct, `~x` calls its `__invert__` and has
that method's result type. A struct's `not x` inverts the result of
`x.__bool__()` instead.
The name of a function of the program that no variable hides, with no
call, is the function as a value, of its function type, and a call of a
variable, a field or any other expression of a function type is a call of
that value, as the section "Inference of function values" says. An
argument passed `mut` or `ref` that is a place is not read, but a
function's name there is still the function as a value, and a subscript
of a struct that declares `__getitem__` passed `mut` is a call of its
getter: a temporary that its setter stores back, the reference it
returns, or a value that may not change (`getterSubscript`), as is the
receiver of a method of its element (`TyEnv.elementCall`). A call or a method call
has the result of its signature; a call of an overloaded function,
initializer or method names the declaration that fits
its arguments best and has its result. For a method, the choice
uses the resolved receiver's type and mutability, as the section "Overloads the
subset keeps" sets out (`TyEnv.overloadCall`); each argument is
inferred once, for the choice and for the declaration chosen
(`inferArgsWith`). A call of a generic function or method runs the
instance its arguments' types name (`genericCall`). Defaults fill left-out arguments
(`defaultArgs`). A call `p.__getitem__(i)` of a list's getter with one
argument is the subscript `p[i]`, also as the base of another
subscript. So are most calls
`p.unsafe_get(i)` of a list, and an array's getter with an index read at
run time, and a call of an array's `concat` is named with the size of its
argument. A call of `extend` on a list takes its overload name from the
argument’s type (`sequenceMethodName`, `listSubscript`). A call of `byte_length`
on a list is named with the size of its element type
(`MojoGrimoire.Check.sizedMethodName`). A call of a struct that cannot be built
still has the struct's type, so that validation reports why, and `len`
gives an $`\mathsf{Int}`. Its one argument, when the program declares no
function or struct `len` and no variable hides it, is inferred by
`inferLenArgs`. It borrows a bare `p^`, as does each argument of the
built-in `print` or `String`. A literal left open is converted as Mojo converts it to `len`'s
parameter, by `inferLenLiteral`. Its first element is inferred
once, by this rule in turn when it is a literal left open, and the
literal is $`\mathsf{Array}[t, n]` of that element's type $`t`, which
each other element is expected to have (`lenConverted`). An empty
literal, or one whose first element is, has no type, and stays open.
In `String` and `print` used as a value, a nested literal takes the
same type as in a `print` statement (`TyEnv.printArg`).
A call of `range`, when the program declares no
function or struct `range`, expects an $`\mathsf{Int}` of each argument, by
`rangeParams`. The number of bounds and the scalar type determine the
range type. A range or range method called with the wrong number of
arguments supplies no result type. The library's `iter` preserves the range type.
Its `next` gives the scalar type. Both infer the operand with no type
expected. A range subscript calls the getter without converting
the index to `Int` in advance, so a list literal cannot satisfy its
index parameter. The transfer `r[i]^` also evaluates the getter.
Both expressions give a reference parameter a read-only value.
A call of a name that a variable in scope hides
follows no signature and has no type, so that validation rejects it, unless the variable has function type or its struct declares `__call__`. A method call
$`p.m(e^*)` whose receiver's struct has no method $`m` but a field $`m`
whose struct declares `__call__` is a call of that `__call__` on the
place $`p.m`, its arguments inferred against the method's parameters
after `self`. A field of function type calls its value. This applies
to `p.copy()` too when $`p`'s struct has a field `copy`. Each call of a `__call__` is built by
`callOfCallable`. A method call whose receiver $`x` is no variable in
scope but names a struct of the program, and that is no slice, is a call
of the method as a function, $`x.m` (`methodCallee`), with the method's own parameters and
its receiver first, which a written $`S.m(r, \ldots)` passes by the
method's `self` convention; `Self` in a struct's own methods is its name
(`Expr.withSelf`). A method that neither the struct nor its traits supply is an
unknown attribute of the struct's name, as Mojo reports it. An operator, a
subscript read as a value and a call whose operand is a struct that
has the method are calls of the method that `chooseBinary` and
`declaredMethod` pick, with the type of its result: a subscript calls
`__getitem__`, its index expected to have the type of the getter's
parameter; an
operand that is a literal is inferred as an argument of the method's
other parameter, as `inferArg` passes it (`literalArg`), so that one
passed `mut` or `ref` stays a temporary. The elements of an open literal
are resolved before comparing candidates, including function names and
calls through function values. Each candidate can supply a type to the
literal without resolving those elements again. The operator has the
selected method’s result type, including a result written with `out`. `not` on a
struct applies the $`\mathtt{\_\_invert\_\_}` of what its `__bool__`
gives, and `and` and `or` convert each
struct operand with `__bool__` (`toBool`), unless both have the same
struct type, which the operator then gives. The mixed test borrows
a bare `p^` on the left before passing it to `__bool__`. They convert an
$`\mathsf{Int}`, a `String` or a list too, with $`\mathsf{truth}`, unless both
operands have the same such type, which they then give, and `not` and
$`\mathsf{truth}` borrow a bare $`p\,\hat{}` of an $`\mathsf{Int}`,
a `String` or a list (`borrowedTransfer`). A comparison borrows a
bare operand $`p\,\hat{}` that it takes by `read` or `ref`, which becomes
the place $`p\,\hat{}` (`borrowedOperand`): either operand of an
array's or a list's comparison (`seqTy`), and one of a struct's method
whose parameter for it, `self` or the other, is `read` or `ref`; for a
reflected method, the left operand goes to the other parameter and the
right one to `self`. Any other call with no signature has no type. A literal left open takes the type expected where
it stands, a list type or an array type, and validation compares an
array's size with the literal's length. With no list or array expected, it is
an array of its elements, of the type of the first: Mojo's
$`\mathsf{Array}[t, n]`. Inference gives that type to what holds the
literal, and leaves the literal's own type $`?`, so that validation
tells it from a literal that initializes an expected type.
A literal $`[e]` left open where an $`\mathsf{Int}` is expected, whose one
element has the type $`\mathsf{Int}` when it is expected to, is an
$`\mathsf{Int}`: $`e` itself, which Mojo reads as that operand, or,
when $`e` is `foldable`, $`[e]_{\mathsf{Int}}`. The arguments of a call,
by `inferArgs`, keep a literal passed `mut` or `ref` as
$`[e]_{\mathsf{Int}}`: Mojo passes a temporary there, not the place or the
reference $`e` names, so `mut` rejects it, and `ref` gets a temporary
filled from $`e` when the call is made, which a returned reference keeps,
so it does not see a later change. A place passed `mut` or `ref`
stays a place. A subscript of a user-defined struct there is not read
through its getter. A literal of any other
length left open where an $`\mathsf{Int}` is expected is
$`[e^*]_{\mathsf{Int}}`, of type $`\mathsf{Int}`, with an
$`\mathsf{Int}` expected of each element, as SIMD's initializer takes
them; validation rejects it. A function that returns
a reference expects no type of the values it returns. An index of a list,
array or `Int` is expected to be
an $`\mathsf{Int}`, and so is either operand of an operator other than
`and` and `or` whose other operand is an $`\mathsf{Int}`, as Mojo reads it. The section on choosing
a binary operation gives the expectations for literals in comparisons.
$`\mathsf{List}[u](e^+)` is a list of $`u`, whose arguments are expected
to have no type. Its one argument $`p\,\hat{}` becomes the place
$`p\,\hat{}` (`borrowedTransfer`), which Mojo borrows, since the
initializer takes it by `ref`; so does the argument $`p\,\hat{}` of
$`q.\mathtt{\_\_init\_\_}` on a list $`q`. The elements of a literal are expected to have its
element type, and the arguments of a call the types of its parameters; the
argument of `append` is expected to be an element of the list, and the
index of `pop(i)` an $`\mathsf{Int}`. The drops
that the destruction of values adds have the type of their operation. Inference fills
in the literals inside an expression as it goes; where it finds no type,
it gives none. A transfer $`p\,\hat{}` of a value used by value, an
$`\mathsf{Int}`, a $`\mathsf{Bool}`, a $`\mathsf{None}` or a
`TrivialRegisterPassable` struct, becomes the place $`p`, since Mojo does
not move such a value, wherever $`p` is: also an element of a list or an
array, or a field of one, and before a field or a method, which then take
$`p` itself.
:::

```pins
MojoGrimoire.Check.rangeMethod 6985041296482454891

MojoGrimoire.Check.rangeMethodBuilder 13162397205006623860

MojoGrimoire.Check.iterationResult 8210781129244449919

MojoGrimoire.Parse.TyEnv.iterationType 8326001734703000882

MojoGrimoire.Parse.TyEnv.methodResult 15936529636553561218

MojoGrimoire.Parse.TyEnv.rangeRead 75836045243639530

MojoGrimoire.Parse.TyEnv.rangeResult 15613520639727838386

MojoGrimoire.Parse.inferPlace 11880816226309172961

MojoGrimoire.Parse.inferExpr 10272999142768551954

MojoGrimoire.Parse.literalResult 6301658394793836328

MojoGrimoire.Parse.inferArgs 17755868355736695218

MojoGrimoire.Parse.inferArg 6214631906816406064

MojoGrimoire.Parse.inferLenArgs 2370773992476706730

MojoGrimoire.Parse.inferLenLiteral 10753144150549990666

MojoGrimoire.Parse.inferList 748304814689087742

MojoGrimoire.Parse.inferArgsWith 13977963810010337580

MojoGrimoire.Parse.TyEnv.indexResult 17136901017830781625

MojoGrimoire.Parse.InferredPlace.read 5892124387374544180

MojoGrimoire.Parse.TyEnv.mutableAt 17184621908442757505

MojoGrimoire.Parse.TyEnv.mutableArgs 12385302099919902913

MojoGrimoire.Parse.TyEnv.collectionType 12771671595906310630

MojoGrimoire.Parse.TyEnv.stringConversion 18353357425088993066

MojoGrimoire.Parse.TyEnv.binary 16083515544589313094

MojoGrimoire.Parse.stringReceiver 12208058626008464052

MojoGrimoire.Parse.getterSubscript 3233539949108337817
```
