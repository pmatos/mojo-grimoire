import VersoManual
import MojoGrimoire.Parse.NamedMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members called by their names" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.namesType? MojoGrimoire.Parse.makesNoNumber MojoGrimoire.Parse.TyEnv.construction MojoGrimoire.Parse.receiverValue
*Definition: a type as a receiver.* A name is a type's where no variable hides
it. The value `T(e^*)` is what the constructor of $`T` makes of the arguments, for a
struct, `Int`, `Bool`, `String`, a number type, and a list or an array with no arguments. A
list, an array of several elements or a range makes no number and no `Bool`: such a
call fits no overload of `__init__`.
:::

:::readable MojoGrimoire.Parse.numberOperators MojoGrimoire.Parse.numberComparisons MojoGrimoire.Parse.namedOperator? MojoGrimoire.Parse.namedFunction?
*Definition: the operator that a method is.* `x.__add__(y)` is `x + y`, and each
other operator of a number has such a method. `y.__radd__(x)` is `x + y` too. A
`Bool` has only `&`, `|`, `^` and the comparisons. `__bool__`, `__int__`, `__float__`, `__abs__`,
`__round__` and `__divmod__` are the functions `Bool`, `Int`, `Float64`, `abs`,
`round` and `divmod`.
:::

:::readable MojoGrimoire.Parse.writtenNumber MojoGrimoire.Parse.TyEnv.numberMethod MojoGrimoire.Parse.misfitOf MojoGrimoire.Parse.TyEnv.numberUpdate
*Rule: operators by name.* A call of such a method on a number is the operator on
the receiver and the argument, a literal of which takes the type of the receiver.
Another type of operand is a `typeMismatch`. The receiver
runs first, also where it is the right operand. `x.__iadd__(y)` on a line of its own is
`x += y`. The power in place takes an `Int` only: another number is a `typeMismatch`, and
a literal of a fraction a `violatedConstraint`. A number written out has a type
of its own, which has the operators, `__int__` and `__bool__`, and `__float__` when it has
a fraction, but not the other functions. `n.__mlir_index__()` of an integer is its index, and that of a `Bool`, of a
number with a fraction or of a vector of several lanes is an error.
:::

:::readable MojoGrimoire.Parse.TyEnv.numberArgs
*Rule: the names of the operands.* `x.__add__(rhs=y)` is `x.__add__(y)`, and
`Int.__pow__(exp=2, self=x)` is `Int.__pow__(x, 2)`. A name that the method does
not have is an error.
:::

:::readable MojoGrimoire.Parse.namesGeneric MojoGrimoire.Parse.TyEnv.genericMethod
*Rule: a method called through a generic type.* The name of a generic type $`T` of the library, with
its arguments or without, is that of the type where the program declares no struct of that name and
has imported it if it must. The call `T.m(x, e^*)` is then `x.m(e^*)` when the type of $`x` is
$`T`, or is $`T` with some arguments where the name has none. A list literal has the type `List` in
`List.m([1, 2])`, while an array is no `List`. An $`x` of another type is a `typeMismatch` where
$`T` has one method $`m`, and fits none of them, `noMatchingInit`, where it has several.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeMemberCall
*Rule: a call of a member that is no method.* For a list, an array or a view `s` of elements of the
type `T`, `s.T(e)` is `T(e)`. A constant, such as `s.mut`, cannot be called.
:::

:::readable MojoGrimoire.Parse.bytesRead?
*Rule: a number of given bytes.* `T.from_bytes(bs)`, for a type $`T` of numbers or of vectors, takes one
array of bytes, or a literal of one, and the order of the bytes in brackets. The operation is on
an array as long as the type of `bs` says, or the literal is.
:::

:::readable MojoGrimoire.Parse.misheld MojoGrimoire.Parse.TyEnv.initTakes MojoGrimoire.Parse.TyEnv.madeThrough
*Rule: a new value through another.* `p.__init__(e^*)` is `T(e^*)`, where $`T` is the type
of $`p`. The place $`p` is found first: a call in it runs, and what it gives dies before
the arguments run. When no initializer of $`T` takes the arguments, the call is a `noMatchingMethod`,
where `T(e^*)` is a `noMatchingInit`. For an optional type, `p.__init__()` makes the value `None`,
and `p.__init__(e)` one that holds $`e`, which must have the type of what the optional holds. An array takes no argument there but `fill=e`.
:::

:::readable MojoGrimoire.Parse.TyEnv.namedMember MojoGrimoire.Parse.refusesCount
*Rule: members by name.* `P.__init__(e^*)` is `P(e^*)`, and so is `p.__init__(e^*)`
for a value $`p` of the type $`P` (`madeThrough`): a new value, while $`p` stays as it is and is
not even used, unless it is a transfer, which reads what it names. A type of variants takes a type in brackets too (`chosenInit?`). `T.copy(x)` is a copy of $`x`. For a type $`T` of the language,
`T.m(x, e^*)` is `x.m(e^*)`, and a number written out for $`x` has the type $`T`. A value
$`x` of another type is a `typeMismatch` when $`T` has the method $`m`, and so is the
other operand of an operator. The number of arguments is looked at first:
`String.upper(1, 2)` is an `arityMismatch`. A literal of a text given to a method of `String` that a literal lacks, as
in `String.__len__("ab")`, becomes a `String`.
`T.from_bytes(e)` for a type of numbers makes a number of the bytes `e`.
:::

:::readable MojoGrimoire.Parse.TyEnv.constantFound? MojoGrimoire.Parse.TyEnv.endedNumber
*Rule: members that only find the value.* What a type alone gives may be named on a value that a call or a subscript finds, as
in `make().MAX`: the value is found, and then the constant is the result. `p.__deinit__()` on a number or a `Bool` finds $`p` and does nothing else.
:::

:::readable MojoGrimoire.Parse.TyEnv.viewInit?
*Rule: `__init__` on a view.* `s.__init__(…)` makes a new view and leaves `s` as it is. With no argument the
new view has no elements, and with a list or an array it is `Span(…)` of it.
:::

```pins
MojoGrimoire.Parse.misheld 16663654320680877346

MojoGrimoire.Parse.TyEnv.constantFound? 7672138792466695617

MojoGrimoire.Parse.TyEnv.endedNumber 17678675972435766894

MojoGrimoire.Parse.TyEnv.namesType? 12916688420832839545

MojoGrimoire.Parse.makesNoNumber 16777628455969942815

MojoGrimoire.Parse.TyEnv.construction 14309724708603554129

MojoGrimoire.Parse.receiverValue 15844571592625932444

MojoGrimoire.Parse.numberOperators 15024087250419497150

MojoGrimoire.Parse.numberComparisons 15931470009832872884

MojoGrimoire.Parse.namedOperator? 10738373066306884367

MojoGrimoire.Parse.namedFunction? 1239211265025883903

MojoGrimoire.Parse.writtenNumber 166313804457964830

MojoGrimoire.Parse.TyEnv.numberMethod 6966664981463081069

MojoGrimoire.Parse.TyEnv.numberUpdate 15230465604317798029

MojoGrimoire.Parse.TyEnv.namedMember 9273057905537096586

MojoGrimoire.Parse.namesGeneric 12731460062443603710

MojoGrimoire.Parse.TyEnv.genericMethod 11483717616764207370

MojoGrimoire.Parse.bytesRead? 2503729979399570507

MojoGrimoire.Parse.TyEnv.numberArgs 12062177075231097015

MojoGrimoire.Parse.misfitOf 6329455615440548715

MojoGrimoire.Parse.refusesCount 14393099281065204852

MojoGrimoire.Parse.TyEnv.typeMemberCall 12312182110831973840

MojoGrimoire.Parse.TyEnv.viewInit? 12053957612524772186

MojoGrimoire.Parse.TyEnv.initTakes 7270015324490633230

MojoGrimoire.Parse.TyEnv.madeThrough 3078892902539299703
```
