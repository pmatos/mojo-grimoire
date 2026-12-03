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

:::moduleDocs (fingerprint := "5126709070136403276")
:::

Type inference inside expressions, for `MojoGrimoire.Parse.Infer`.

Inference follows the program's declarations: the types of the
parameters, of the variables declared so far, of the fields of each
struct, and the signature of each call and method call. A variable takes the
type of its initial value, `None` for a call that returns nothing (#131),
unless it declares one. A literal takes the type expected where it
stands: the declared type of its variable, the type of the place it is
assigned to, the function's result when it is returned, the parameter it
is passed to, or the element type of the literal or list that holds it.
A literal `[e]` of one `Int` element where an `Int` is expected is an
`Int`, the value of `e`, as Mojo's `SIMD` initializer from a list literal
makes it (#103). Mojo reads it as it reads the operand `e`: a place in it
is read once every operand of the operation is evaluated, and destroyed
then. So inference puts `e` in its stead, unless `e` is made only of
literals and operators: that literal stays, typed `Int`, since Mojo does
not compute an index that holds it when it compiles the program. Passed
`mut` or `ref`, the literal is a temporary, so it stays too
(`inferArg`), and a function that returns a reference expects no
`Int` of what it returns, which must be a place. A literal of any other
length where an `Int` is expected is typed `Int` too, and so is each of
its elements, as SIMD's initializer takes them; the checker rejects it
(#153, #154). An `Int`
is also expected by an index, and by either operand of an operator other
than `and` and `or` whose other operand is an `Int`, as Mojo reads it
(#160). A literal compared with an array or a list is expected to have
that operand's type, as the argument of its comparison method, when it
fits it (`MojoGrimoire.Check.literalFits`): on the right, of the left
operand, and on the left, of a right operand that is no literal and
whose comparison conforms (#166), unless either operand is `List[u]()`,
or a literal that holds a place whose value is not implicitly copyable
and that the checker does not convert by its fit
(`MojoGrimoire.Check.keepsBefore`, #338): such a literal on the left
that fits is converted, and one on the right, beside an operand that is
no literal, that does not fit keeps no type. Beside a literal on the
left, whose type is an array, the right one is expected to have none
either way.
The right operand of `==` or `!=` whose left operand is a list is
expected to have the list's type unless it does not fit it, also when its
fit is not known (#185). Where none is expected, it is an `Array[t, n]` of its `n` elements, with
the type `t` of the first, as in Mojo: inference gives that type to what
holds the literal, and leaves the literal's own type `unknown`, so that the
checker tells a literal that initializes an expected type from one that
takes the type of its elements (#46). Passed to the built-in `len`, a
literal with no type expected is expected to have the type `Array[t, n]`
of its first element's type `t`, which this rule gives when that element
is such a literal, so that its other elements are converted to `t`, as
the compiler converts the literal to `len`'s parameter; an empty literal,
or one whose first element is, has none (`inferLenLiteral`, #341). What
inference cannot find stays `unknown`, which the checker rejects as a type
that may not be declared, once it has checked the initializer, whose own
error comes first (#123).
`List[u](e₁, …, eₙ)` is a list of `u`; nothing is expected of its
arguments. With one argument, `e`, Mojo takes it by `ref`, which borrows
`p^`: inference gives it the place `transferred p` (#103). A call of
`range` that the program does not declare expects an `Int` of each of its
arguments, as the standard library's `range` does (#121). A call of a name
that a variable in scope hides follows no signature and has no type: the
checker rejects it, once it has typed the arguments (#176), unless the
variable's struct declares `__call__`. So does a method call `p.m(…)` of
a field `m`, when the receiver's struct has no method `m`: a field whose
struct declares `__call__` calls it, on the place `p.m` (#196). `p.copy()`
is such a call when `p`'s struct has a field `copy`.

An operator, a subscript read or assigned, an in-place operator and a
call whose operand is a struct that declares the method become calls of
the method, as
`MojoGrimoire.Parse.Dispatch` decides (#191); a literal operand is
inferred as an argument of the method's other parameter (`inferArg`,
`literalArg`), so that one passed `mut` or `ref` stays a temporary. `not`,
`and` and `or` convert a struct operand with its `__bool__`, and the
last two an `Int` or a list too (`toBool`), unless both operands of `and`
or `or` have the same such type, which the operator then gives (#187).
Inference knows which
variables may not change, so that a method whose `mut` parameter an
operand cannot be passed to is not chosen: a `ref` binding may change
what it points to when its target, once inferred, may, such as a call of
a method that returns a reference through a `mut` parameter, or a place
of a variable that may change, also through `q^`, whose transfer has no
effect there, as the checker's `refTarget` reads it. The value of an
assignment through a setter is read as it is evaluated (`eagerValue`). A
subscript passed `mut` or `ref`, bound with `ref` or returned as a
reference stays a place, which the model does not yet read through a
getter (#198).

A bare `p^` on an operand of a comparison that borrows it, an array's or
a list's, or a struct's method whose parameter for it is `read` or `ref`,
is the place `transferred p`: Mojo warns that the transfer has no effect,
and `p` stays usable (`borrowedOperand`, #84). One passed to a `var`
parameter stays a transfer, which moves the value.

Inference also gives `p^` its meaning when `p` is an `Int`, a `Bool` or
`None` (#131).
Mojo does not move such a value: it warns that the transfer has no effect,
and uses the place `p`, which is what inference puts in its stead. That
holds wherever `p` is, also an element of a list or an array, or a field of
one, which keeps its value.

:::readable MojoGrimoire.Parse.literalArg (fingerprint := "2281211208117759758")
*Definition: a literal argument.* Given the form that inference gave a
literal passed to a parameter, with the parameter's type expected, the
argument is that form; when the parameter is `mut` or `ref` and the
literal became an $`\mathsf{Int}`, it is put back in a literal, so that
it stays a temporary. It infers nothing itself, and its callers pass it
only the form of a literal.
:::

:::readable MojoGrimoire.Parse.borrowedOperand (fingerprint := "15592028213812557815")
*Definition: a borrowed operand.* Given a comparison operator and whether
the comparison takes an operand by `read` or `ref`, a bare transfer
$`p\,\hat{}` there becomes the place $`p\,\hat{}` (`borrowedTransfer`),
which Mojo borrows: it warns that the transfer has no effect, and $`p` stays usable (#84).
Any other operand, and any operand of another operator, is unchanged, so
a transfer passed to a `var` parameter still moves the value.
:::

:::readable MojoGrimoire.Parse.seqTy (fingerprint := "16597009420801550771")
*Definition: an array or a list type.* A type is one whose comparisons
take their operands by `read` when it is an array's or a list's.
:::

:::readable MojoGrimoire.Parse.lenConverted (fingerprint := "10627972790977335799")
*Definition: a literal converted for `len`.* Given the form and the type
of the first element of a literal passed to `len`, and a way to infer
its other elements given the types expected of them, the literal is
$`\mathsf{Array}[t, n]` of the first element's type $`t`, with $`t`
expected of each other element (#341). When the first element has no
type, as an empty literal, the literal stays open and nothing is
expected of the others.
:::

:::readable MojoGrimoire.Parse.inferPlace MojoGrimoire.Parse.inferExpr MojoGrimoire.Parse.inferArgs MojoGrimoire.Parse.inferArg MojoGrimoire.Parse.inferLenArgs MojoGrimoire.Parse.inferLenLiteral MojoGrimoire.Parse.inferList (fingerprint := "3653888247286867873")
*Definition: the types of places and expressions.* A variable has its
declared type, a field the type its struct declares, and an element the
element type of its list or array, or $`\mathsf{Int}` for the element of
an $`\mathsf{Int}` (#127), and $`p\,\hat{}` the type of $`p`. A literal has its own type, and
`p.copy()` the type of $`p`. A negation gives an $`\mathsf{Int}`, `not` a
$`\mathsf{Bool}`, and a binary operator the type of its result, as above.
A call or a method call
has the result of its signature. A call of a struct that cannot be built
still has the struct's type, so that the checker reports why, and `len`
gives an $`\mathsf{Int}`. Its one argument, when the program declares no
function or struct `len` and no variable hides it, is inferred by `inferLenArgs`: a
literal left open is converted as the compiler converts it to `len`'s
parameter, by `inferLenLiteral` (#341). Its first element is inferred
once, by this rule in turn when it is a literal left open, and the
literal is $`\mathsf{Array}[t, n]` of that element's type $`t`, which
each other element is expected to have (`lenConverted`). An empty
literal, or one whose first element is, has no type, and stays open. A call of `range`, when the program declares no
function or struct `range`, expects an $`\mathsf{Int}` of each argument, by
`rangeParams` (#121). A call of a name that a variable in scope hides
follows no signature and has no type, so that the checker rejects it
(#176), unless the variable's struct declares `__call__`. A method call
$`p.m(e^*)` whose receiver's struct has no method $`m` but a field $`m`
whose struct declares `__call__` is a call of that `__call__` on the
place $`p.m`, its arguments inferred against the method's parameters
after `self` (#196), and a method call otherwise. So is `p.copy()` when
$`p`'s struct has a field `copy`. Each call of a `__call__` is built by
`callOfCallable`. An operator, a
subscript read as a value and a call whose operand is a struct that
declares the method are calls of the method that `chooseBinary` and
`declaredMethod` pick, with the type of its result: a subscript calls
`__getitem__`, its index expected to have the type of the getter's
parameter; an
operand that is a literal is inferred as an argument of the method's
other parameter, as `inferArg` passes it (`literalArg`), so that one
passed `mut` or `ref` stays a temporary (#191). Such a literal is inferred
once with the type of the parameter that the choice of method tries, and
that inference is used again for the argument when the parameter is the
same, so that nested operators cost no more at each level. `not` on a
struct negates what its `__bool__` gives, and `and` and `or` convert each
struct operand with `__bool__` (`toBool`), unless both have the same
struct type, which the operator then gives (#191). They convert an
$`\mathsf{Int}` or a list too, with $`\mathsf{truth}`, unless both
operands have the same such type, which they then give, and `not` and
$`\mathsf{truth}` borrow a bare $`p\,\hat{}` of an $`\mathsf{Int}` or
a list (`borrowedTransfer`, #187). A comparison borrows a
bare operand $`p\,\hat{}` that it takes by `read` or `ref`, which becomes
the place $`p\,\hat{}` (`borrowedOperand`, #84): either operand of an
array's or a list's comparison (`seqTy`), and one of a struct's method
whose parameter for it, `self` or the other, is `read` or `ref`; for a
reflected method, the left operand goes to the other parameter and the
right one to `self`. Any other call with no signature has no type. A literal left open takes the type expected where
it stands, a list type or an array type, and the checker compares an
array's size with the literal's length. With no list or array expected, it is
an array of its elements, of the type of the first: Mojo's
$`\mathsf{Array}[t, n]`. Inference gives that type to what holds the
literal, and leaves the literal's own type $`?`, so that the checker
tells it from a literal that initializes an expected type (#46).
A literal $`[e]` left open where an $`\mathsf{Int}` is expected, whose one
element has the type $`\mathsf{Int}` when it is expected to, is an
$`\mathsf{Int}` (#103): $`e` itself, which Mojo reads as that operand, or,
when $`e` is `foldable`, $`[e]_{\mathsf{Int}}`. The arguments of a call,
by `inferArgs`, keep a literal passed `mut` or `ref` as
$`[e]_{\mathsf{Int}}`: Mojo passes a temporary there, not the place or the
reference $`e` names, so `mut` rejects it, and `ref` gets a temporary
filled from $`e` when the call is made, which a returned reference keeps,
so it does not see a later change (#103). A place passed `mut` or `ref`
stays a place: a subscript of a struct there is not read through its
getter (#198). A literal of any other
length left open where an $`\mathsf{Int}` is expected is
$`[e^*]_{\mathsf{Int}}`, of type $`\mathsf{Int}`, with an
$`\mathsf{Int}` expected of each element, as SIMD's initializer takes
them; the checker rejects it (#153, #154). A function that returns
a reference expects no type of the values it returns. An index is expected to be
an $`\mathsf{Int}`, and so is either operand of an operator other than
`and` and `or` whose other operand is an $`\mathsf{Int}`, as Mojo reads it
(#160). A literal compared with an array or a list is expected to have
that operand's type when it fits it: on the right, of the left operand,
and on the left, of a right operand that is no literal and whose
comparison conforms (#166), unless either operand is `List[u]()`, or a
literal that holds a place whose value is not implicitly copyable and
that the checker does not convert by its fit (`keepsBefore`, #338): such
a literal on the left that fits is converted, and one on the right,
beside an operand that is no literal, that does not fit keeps no type.
Beside a literal on the left, an array, the right one is expected to
have no type either way. The right operand of $`==` or $`!=` whose
left operand is a list is expected to have the list's type unless it
does not fit it, as the argument of its `__eq__` or `__ne__` (#185). Each
operand that is not a literal is inferred first, with no type expected,
and a literal operand once, with $`\mathsf{Int}` expected when the rules
above say so, and otherwise with no type expected, and then given the
other operand's type when the rules above say so (`TyEnv.compared`).
$`\mathsf{List}[u](e^+)` is a list of $`u`, whose arguments are expected
to have no type. Its one argument $`p\,\hat{}` becomes the place
$`p\,\hat{}` (`borrowedTransfer`), which Mojo borrows, since the
initializer takes it by `ref` (#103). The elements of a literal are expected to have its
element type, and the arguments of a call the types of its parameters; the
argument of `append` is expected to be an element of the list, and the
index of `pop(i)` an $`\mathsf{Int}`. The drops
that elaboration inserts have the type of their operation. Inference fills
in the literals inside an expression as it goes; where it finds no type,
it gives none. A transfer $`p\,\hat{}` of an $`\mathsf{Int}`, a
$`\mathsf{Bool}` or a $`\mathsf{None}` becomes the place $`p`, since Mojo does not move such a
value, wherever $`p` is: also an element of a list or an array, or a field
of one.
:::

:::readable MojoGrimoire.Parse.unsignedResult (fingerprint := "17872486900115442035")
*Definition: expected types of arguments.* The arguments of a call or a
method call are expected to have the types of the parameters of its
signature, for the number of arguments of the call, and those of a call
with no signature nothing. So `append` takes an element of its list,
`pop()` nothing and `pop(i)` an $`\mathsf{Int}`, and a struct that cannot
be built takes nothing. A call with no signature has the type of a
struct the program declares, `len`'s $`\mathsf{Int}`, or none.
:::
