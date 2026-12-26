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
list or an array that is no number, while a number that is no integer
violates a constraint (`violatedConstraint`), and any misfit of a list's `pop`,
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

:::readable MojoGrimoire.Check.lacks MojoGrimoire.Check.missingGetter MojoGrimoire.Check.rejectMissingGetter MojoGrimoire.Check.unaryMisfit
*Rule: a method that a type lacks.* A value whose type is known and lacks
the method $`m` gives `missingMethod` of that type and $`m` (`lackedMethod`). Every type of
tuples has the comparisons, but they require that each element has them, and
give `violatedConstraint` otherwise, as a method of a dictionary does that
needs copies of pairs that have none (`constrainedLookup`), and `unprovenConstraint` when
only a type parameter is in the way (`constraintError`). A variable that keeps a
method of a type, called with no arguments, lacks the value to work on, which is
`arityMismatch`. A unary
operator's misfit is that its operand's type lacks the
operator's method; a binary operator's is `binaryMisfit`'s, with
the comparisons of arrays and lists
(`MojoGrimoire.Check.Compare`). A subscript of a struct that declares
`__setitem__` but no `__getitem__` gives `missingMethod` of
`__getitem__` when it is read (`missingGetter`), and so does an attribute `a.x` of one that declares
`__setattr__` but no `__getattr__`, unless the setter's
signature fails to resolve, whose error comes first; Mojo reports it once
the subscript's receiver is typed, before its index
(`rejectMissingGetter`). A type written with its parameters takes no more of
them: `List[Int][0]` is `arityMismatch`.
:::

:::readable MojoGrimoire.Check.seqCompare MojoGrimoire.Check.seqCompare.modelled MojoGrimoire.Check.seqCompare.conforms
*Definition: comparable arrays and lists.* Two arrays compare when their
element type conforms to `Comparable`, to order them, or to `Equatable`,
for $`==` and $`!=`; two lists compare with $`==` and $`!=` when their
element type conforms to `Equatable`. Numbers, $`\mathsf{Bool}`, `String`
and arrays of them conform, and lists of them to `Equatable`. Pointers conform to both, by their address. Neither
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
It takes a view as well.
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
checked last (`callOrder`). The places that the pointers in a list, an array or a struct lead to count as
such locations when it is the receiver, unless the method only stores or looks at a pointer (`looksOnly`, `storesValue`). A method that changes the elements of a view needs one that
may change them: `fill` is `violatedConstraint` where it is known that they may not, and
`unprovenConstraint` where only the caller knows. A generic index, which the `unsafe_get` of an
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
A method of a view that changes elements needs a view that can change them,
and records a change of the elements and not of the list. Two lists of views can be compared only
when they show the same text (`showsSame`), else `typeMismatch`.
The target that a method of a pointer names must hold a value when it is read
(`readTarget`). The pointer itself is not read again after the arguments
(`readAgain`).
:::

:::readable MojoGrimoire.Check.typedFirst MojoGrimoire.Check.throughGetter
*Rule: typing first.* When a check fails with an error of the type
phase, what Mojo types before it is typed first, in the type
phase, and an error found there comes first (`typedFirst`); an error of
a later phase comes only once the type phase has passed it. A place that
goes through a subscript of a struct that declares `__getitem__` or
`__setitem__` has no type here, since the model types such a subscript
only through the call that inference makes of it, and is left to
the checks that report its error (`throughGetter`). A number has one element,
whose type is known, and is no such struct.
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

```pins
MojoGrimoire.Check.afterMethod 15668284759930542169

MojoGrimoire.Check.lacks 2683290459690854386

MojoGrimoire.Check.missingGetter 11080790689881763140

MojoGrimoire.Check.rejectMissingGetter 18439731265235307765

MojoGrimoire.Check.unaryMisfit 14443246769438191089

MojoGrimoire.Check.seqCompare 1200932354546201470

MojoGrimoire.Check.seqCompare.modelled 11496640084383522750

MojoGrimoire.Check.seqCompare.conforms 16911391488559074657

MojoGrimoire.Check.seqMisfit 3188310630961921415

MojoGrimoire.Check.seqCallMisfit 13900005669693859232

MojoGrimoire.Check.lenMisfit 293011706415961678

MojoGrimoire.Check.lenCall 8096113162229211106

MojoGrimoire.Check.methodCall 16825775842676481863

MojoGrimoire.Check.operatorArity 4946874952744500260

MojoGrimoire.Check.operatorMisfit 13601727014169234870

MojoGrimoire.Check.typedFirst 8794270310748297134

MojoGrimoire.Check.throughGetter 5991640023594255969

MojoGrimoire.Check.rejectCalledVar 8276844544946536678

MojoGrimoire.Check.requireInPlace 6075528109034991136

MojoGrimoire.Check.settleOperands 6514795425526002059

MojoGrimoire.Check.recheckIntElemArgs 12988797869242589781
```
