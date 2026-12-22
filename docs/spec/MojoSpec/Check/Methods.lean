import VersoManual
import MojoGrimoire.Check.Methods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Methods`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Methods: readable blocks" =>

:::moduleDocs
:::

The methods that operators and calls need, and the two errors found from
the types of their operands alone.

Mojo's operators are methods of their operand's type: `a + b` calls
`a.__add__(b)`, `-a` calls `a.__neg__()` and `~a` calls `a.__invert__()`.
`not a`, `a and b` and `a or b` call `__bool__` on each operand. A type that lacks the method
is Mojo's error "'T' does not implement the `__X__` method",
`missingMethod`: a `Bool` has no arithmetic and no negation, a list no
`-`, `//`, `%`, ordering or negation, an array no arithmetic, negation
or `__bool__`, a struct the methods it declares or its traits supply,
and `None` none.
A call of a variable or a field requires a function value or a type
with `__call__`. In `p.m(…)`, when the receiver's struct has no method
`m`, this rule applies to the field `m`. Inside its scope a variable, or a parameter, hides a
function, `len`, `range`, `String`, `print` or a struct of the same name in a call,
and a type of its name in a type (`valueAsType`). An operator or a call whose
operand is a struct that declares the method is a call of the method,
which inference makes (`MojoGrimoire.Parse.Dispatch`): it reaches
validation as any other call, a method that a struct lacks only for
`p += e`. Such a call of `__iadd__` needs a receiver that may change
(`requireInPlace`).

An integer literal, and an expression made only of them and of
arithmetic (`intLiteral`), has the type `IntLiteral`, whose operators have
several overloads: a right operand that is no `Int` fits none, and Mojo reports only that, `noMatchingMethod`. So does an index of a
list or an array that is no `Int`, and any misfit of a list's `pop`,
whose overloads also differ. An index of an `Int` has one overload, and
its misfit stays a type mismatch.

Mojo types every operand before it looks up the method, and
reads them only in a later pass. So validation finds a missing method
from the operands' types (`operandTy`) before it reads them; the operands
are then typed, so that an error inside one comes first (`rejectAfter`).
It finds it again once the operands are read, from their checked types,
when their form did not give one. A misfit of the built-in `len` is found
the same way (`lenCall`), and a wrong number of its arguments once they
are typed. A misfit of a method's overload set is found as
an ordinary call finds its misfit; the type phase finds it before the
flow phase reads the argument, so an uninitialized argument of the wrong
type is its misfit first, as Mojo reports it.

The comparisons of arrays and lists, and the operands they read by
reference, are `MojoGrimoire.Check.Compare`'s.

:::readable MojoGrimoire.Check.operandTy MojoGrimoire.Check.operandTy.formTy MojoGrimoire.Check.operandTy.argumentTy MojoGrimoire.Check.operandTy.rangeElem MojoGrimoire.Check.operandTy.sameTy MojoGrimoire.Check.operandTy.formTys (pin := MojoGrimoire.Check.declaredResult) (pin := MojoGrimoire.Check.iterationResult) (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Definition: the type of an operand from its form.* The type of an
operand is found, without checking or reading it, from its form: a
literal's, a place's type, the result of the function, struct or method
it calls, the literal that a literal's copy or a sum of literals gives
(`StringOp.literalResult`, `formTys`), an $`\mathsf{Int}` for the built-in `len` that nothing hides,
the range type selected by the number of bounds and the scalar type
of the first bound of the built-in `range` (through open literals and
including the result of a call through a function value),
the same range type for `iter` or its element type for `next`
(again including an argument supplied by a function value,
even through inversion), the element type for a range's `__getitem__`,
`Int` for its `__len__`,
the result of its operator, the type of the `__invert__` of the operand
for `~x` or of a struct's `__bool__` result for `not x`, or, for $`\mathsf{and}` and $`\mathsf{or}`
on operands whose forms give the same struct type, $`\mathsf{Int}`,
String or list type, that type, where a quoted literal counts as a String, an array of its first element's type for a
literal with no type expected each of whose elements' forms gives that
type, a quoted literal again counting as a String (one whose element's form gives none, or another type, is left to
checking), a list or an array literal's type, an $`\mathsf{Int}` for $`[e]` of type $`\mathsf{Int}`, and
$`\mathsf{List}[u]` for $`\mathsf{List}[u](\ldots)`. A call of a name
that a variable hides, and any other form, gives none, and so does a
lookup that fails. The operand itself then reports the error.
Bounds of a range, iterator arguments and String positions also use
the result type of a call through a function value, or `None` for
a call of the prelude `print`. For example, when `f` stores a function
that gives an `Int`, the index in `s[f(s)]` is an integer.
:::

:::readable MojoGrimoire.Check.lacks MojoGrimoire.Check.missingGetter MojoGrimoire.Check.rejectMissingGetter MojoGrimoire.Check.unaryMisfit
*Rule: a method that a type lacks.* A value whose type is known and lacks
the method $`m` gives `missingMethod` of that type and $`m`. Every type of
tuples has the comparisons, but they require that each element has them, and
give `violatedConstraint` otherwise. A unary
operator's misfit is that its operand's type lacks the
operator's method; a binary operator's is `binaryMisfit`'s, with
the comparisons of arrays and lists
(`MojoGrimoire.Check.Compare`). A subscript of a struct that declares
`__setitem__` but no `__getitem__` gives `missingMethod` of
`__getitem__` when it is read (`missingGetter`), unless the setter's
signature fails to resolve, whose error comes first; Mojo reports it once
the subscript's receiver is typed, before its index
(`rejectMissingGetter`).
:::

:::readable MojoGrimoire.Check.seqCompare MojoGrimoire.Check.seqCompare.modelled MojoGrimoire.Check.seqCompare.conforms
*Definition: comparable arrays and lists.* Two arrays compare when their
element type conforms to `Comparable`, to order them, or to `Equatable`,
for $`==` and $`!=`; two lists compare with $`==` and $`!=` when their
element type conforms to `Equatable`. Numbers, $`\mathsf{Bool}`, `String`
and arrays of them conform, and lists of them to `Equatable`. Neither
`None` nor a function type conforms. A list has no order. It lacks
the methods and does not conform to `Comparable` as an element. Direct
comparisons between sequences whose elements hold structs are left to
the rules of other operators.
:::

:::readable MojoGrimoire.Check.seqMisfit
*Rule: the misfit of a comparison of arrays or lists.* When one operand of
a comparison is an array or a list that compares, an operand of another
type is a type mismatch, as it cannot be converted: the right one when the
left is such a sequence, and the sequence when the left is a
number or a $`\mathsf{Bool}`. Two sequences of the same type
whose element type does not conform are `violatedConstraint` of their type
and the operator's method.
:::

:::readable MojoGrimoire.Check.seqCallMisfit
*Rule: the misfit of a comparison method called by name.* A call $`a.m(b)`
of one of a sequence's comparison methods, whose named operand $`b` has
another type, is a type mismatch; two sequences of the same type whose
element type does not conform are `violatedConstraint` of the receiver's
type and the method. The misfit is found from the types of the receiver and
of the operand, before either is read. A call with another number of
operands has no misfit here; its arity is reported instead. A call that is
a slice, read or assigned, with a list literal as its start or its end has
the misfit of that literal (`sliceMisfit`), found in the same way.
:::

:::readable MojoGrimoire.Check.lenMisfit MojoGrimoire.Check.lenCall
*Rule: a call of `len`.* The built-in `len` takes one list, array, range or
number, a SIMD vector of width 1, and gives an $`\mathsf{Int}`.
A String or a quoted literal needs an explicit unit. Its length is ambiguous
between UTF-8 bytes, Unicode scalar values and grapheme clusters, so
`len` gives `ambiguousStringLength`. Any other type,
a $`\mathsf{Bool}`, `None` or a user-defined struct, fits none of its overloads:
`noMatchingInit` of that type. A struct's `Sized` conformance
has no effect in this subset. The misfit is
found from the argument's form once the arguments are typed, so that an
error inside one comes first, and again from its checked type once it is
read. Any other number of arguments is `noMatchingInit` of $`?`, once
they are typed.
When its argument gives a reference into a consumed `var` parameter,
reading the argument is `uninitializedUse`.
:::

:::readable MojoGrimoire.Check.methodCall (pin := MojoGrimoire.Check.recheckIntElemArgs) (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit) (pin := MojoGrimoire.Check.settleOperands)
*Rule: a method call.* For `List.index`, argument matching precedes the
equality requirement, which in turn precedes the raising-context check.
For a range initializer on a variable or a field of one, the receiver
supplies only its type. No value is read from it.
The range method `__next__` requires permission to raise once its
receiver and arguments have matched.
A call $`p.m(e^*)` of a method of signature
$`\mathit{sig}`, once the indices of $`p` are checked, takes the method's
receiver by its convention: $`p` is passed as a place, or by value to a
`var self`, or to a `read self` when it is used by value (`byValueIn`),
or, when $`p` is $`q\hat{}` and `self` is `var`, $`q` is consumed once
the arguments are read. A $`p` that is the whole value a call returns,
held in a temporary, is taken by a `var` or `deinit` `self` with no copy,
so a value that cannot be copied may be. A `var` argument that is a transfer is consumed
the same way. The arguments' own expressions come before any misfit, the
receiver is passed before the arguments are matched, a misfit of the
receiver waits for the arguments' own expressions and its implicit copy
for their misfits (`deferMatch`), and the receiver
and the location arguments must not alias a mutable one, which is
checked last (`callOrder`); a generic index, which the `unsafe_get` of an
array takes, is a location passed immutably (`methodArgLocs`). The receiver and the arguments are
checked with the fit
`overload m` when the method has several overloads, `pop` of a list or a
slice, so
that every misfit, a wrong number of arguments or a receiver that may not
change included, is `noMatchingMethod`, and as an ordinary
call otherwise. Once the arguments match, a list's `count` and
`__contains__` and an array's `__contains__` require elements that conform
to `Equatable`. The receiver and the arguments are checked again once all are read, and so
is what a literal argument reads late (`recheckLiterals`); the drops
that a literal argument's build makes are checked then, before the
places the call changes are changed. A `mut` argument stored back, a
subscript read late whose setter stores it, is checked again once the
call is done, as a function's is (`recheckIntElemArgs`): with `w.m(g[d])`,
where `m` takes its argument `mut` and the setter of `g` takes its index
`mut`, a `read` `d` is $`\mathsf{immutablePlace}`. Then the call gives
its result.
A named range initializer checks for changes by earlier getters just
as a direct range constructor does. A struct method loads its pending
arguments in parameter order of priority.
A borrowed receiver must still be readable after a getter has destroyed its last operands.
Before typing the arguments, Mojo resolves the method's signature.
For an operator method, this includes checking the operand count
(`arityMismatch`) and then any required result (`invalidReturn`)
under `operatorMisfit`. For example, `x.__mlir_i1__(unknown)` reports
the method's invalid result before the unknown argument.
A copied receiver passed to a `var self` named by the result origin
is treated as a temporary passed to a `var` origin.
:::

:::readable MojoGrimoire.Check.typedFirst MojoGrimoire.Check.throughGetter
*Rule: typing first.* When a check fails with an error of the type
phase, what Mojo types before it is typed first, in the type
phase, and an error found there comes first (`typedFirst`); an error of
a later phase comes only once the type phase has passed it. A place that
goes through a subscript of a struct that declares `__getitem__` or
`__setitem__` has no type here, since the model types such a subscript
only through the call that inference makes of it, and is left to
the checks that report its error (`throughGetter`).
:::

:::readable MojoGrimoire.Check.noAttributes MojoGrimoire.Check.rejectNoneCopy
*Rule: values without a `copy` method.* $`p.\mathsf{copy}()` with $`p` of type
$`\mathsf{None}` or of a function type is an unknown attribute: neither
has attributes, `.copy()` included, and
Mojo says so as it types the call, before
it reads $`p`. The declared type follows from the path alone. When
that type is $`\mathsf{None}` or a function type, a type error in an index comes first,
but a read before initialization or a constant index out of bounds
comes later. Otherwise the ordinary subscript rules apply. Each index
is checked once in either case. A `copy` that a struct's name lacks
is rejected first.
:::

:::readable MojoGrimoire.Check.rejectCalledVar
*Rule: a called variable.* Within the scope of a variable or a
parameter, its name is the variable, also before it is initialized: a
call $`f(e^*)` where $`f` names one hides the function, `len`, `range`,
`print` or the struct $`f`. A variable whose type has no `__call__` cannot be
called: `missingMethod` of its type and `__call__`, once the arguments
are typed, since Mojo types them first. A variable whose
struct type declares `__call__` never reaches this rule: inference makes
the call one of the method.
:::

:::readable MojoGrimoire.Check.requireInPlace
*Rule: an in-place operator on a struct.* A call of a struct's
`__iadd__`, `__isub__` or `__imul__`, which inference makes of
$`p \mathrel{+}= e`, $`p \mathrel{-}= e` or $`p \mathrel{\times}= e`,
needs a receiver $`p` that may change, once its indices are typed, before
the method is looked up and its arguments checked, whatever the convention
of the method's `self`:
`immutablePlace` otherwise, as Mojo reports it. The operator `s += e` on
a String has the same requirement before $`e` is typed. An explicit call
`s.__iadd__(e)` instead types $`e` first.
:::

:::readable MojoGrimoire.Check.afterMethod
*Definition: what follows a method call.* A call of a struct's method
instantiates its body. A named range constructor has the same
constraint on its elements as `range`, found at instantiation.
An assignment to a slice, plain or augmented, names
a place that may not change, and is `immutablePlace`.
:::

:::readable MojoGrimoire.Check.rejectSliceReceiver
*Rule: a slice of a value that takes none.* A value whose type has no
getter for a slice is rejected once the parts of the slice are typed. An
array has other getters, so the error is `noMatchingMethod` of
`__getitem__`, and a tuple takes an integer, so the error is
`typeMismatch`. Any other value takes no slice, and the error is
`notAList`.
:::

```pins
MojoGrimoire.Check.rejectSliceReceiver 3610875014145953907

MojoGrimoire.Check.rangeMethod 6985041296482454891

MojoGrimoire.Check.rangeMethodBuilder 13162397205006623860

MojoGrimoire.Check.operandTy.argumentTy 6633935684301687213

MojoGrimoire.Check.iterationResult 8210781129244449919

MojoGrimoire.Check.declaredResult 15085948307730834526

MojoGrimoire.Check.operandTy.rangeElem 11168695006195229558

MojoGrimoire.Check.afterMethod 16650066109394698455

MojoGrimoire.Check.operandTy 6681728815086618907

MojoGrimoire.Check.operandTy.formTy 16091124524978477457

MojoGrimoire.Check.operandTy.sameTy 17581391626098775612

MojoGrimoire.Check.lacks 9165118788855733721

MojoGrimoire.Check.missingGetter 1308907409206179198

MojoGrimoire.Check.rejectMissingGetter 1205052998017049754

MojoGrimoire.Check.unaryMisfit 10563125007175787331

MojoGrimoire.Check.seqCompare 3042811189701879470

MojoGrimoire.Check.seqCompare.modelled 11721756641427936369

MojoGrimoire.Check.seqCompare.conforms 14737167579891389017

MojoGrimoire.Check.seqMisfit 3188569542585576544

MojoGrimoire.Check.seqCallMisfit 17083394411987800923

MojoGrimoire.Check.lenMisfit 9635601119644291279

MojoGrimoire.Check.lenCall 11642759631787255279

MojoGrimoire.Check.methodCall 9335629590360378891

MojoGrimoire.Check.operatorArity 10672225867324391013

MojoGrimoire.Check.operatorMisfit 17224459516002925283

MojoGrimoire.Check.typedFirst 12527906039174197249

MojoGrimoire.Check.throughGetter 16777702296084515080

MojoGrimoire.Check.rejectNoneCopy 6292668699120082784

MojoGrimoire.Check.rejectCalledVar 3043078157478825986

MojoGrimoire.Check.requireInPlace 14226137122703313525

MojoGrimoire.Check.noAttributes 13278359881491026912

MojoGrimoire.Check.operandTy.formTys 7087221529181940626

MojoGrimoire.Check.settleOperands 994267892300395126

MojoGrimoire.Check.recheckIntElemArgs 11438560072832696836
```
