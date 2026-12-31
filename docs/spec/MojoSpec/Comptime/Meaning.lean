import VersoManual
import MojoGrimoire.Comptime.Meaning
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What compile-time code means: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.valueOf
*Definition: the value of an expression.* The value of `e` where the type `t`
is expected is what evaluation gives, converted to `t` as an initializer of a
variable is, also by an initializer with brackets. Where the values of parameters
are not known, the value is one of which only the normal form is known. A
function is a value too. A value that a declaration gives whose signature has an error has that error.
:::

:::readable MojoGrimoire.Comptime.headOf MojoGrimoire.Comptime.memberMeaning MojoGrimoire.Comptime.knownStep
*Rule: names with brackets and members.* A name is looked up in the function,
from the inside out, then among the constants, the structs, the traits and the
functions of the file. A parameter of the struct around is `Self.x` and never `x`,
which is an `unknownVariable` there even if the file declares an `x`.
What follows a name is read from the left. When several
functions share a name, brackets after it name one that has parameters in
brackets: `f[Int]`. Several indices, or one by keyword, after a constant that is a value are
a subscript, which the running program evaluates. A field of a
constant is a constant: `N.x` makes a value of the field alone, so `N` need not
be copied. The number in `Array[T, n]`, `StaticTuple[T, n]`,
`IndexList[n]` and `BitSet[n]` is a constant.
A number or a vector `x` has the constants `x.dtype`, a `DType`, and
`x.length`, whatever value `x` has. A `DType` has no such members.
A method after a type, `S.m`, is a function (`methodConstant?`).
The `length` of an array type is its size, and so is that of an array, `a.length`,
also where `a` itself has no value at compile time. In the running program, an array
that a call or a subscript finds is found first, and its length is read then.
The members of `reflect[T]` are
the questions of the next sections.

An argument `x`
of an open type has each parameter of it as `x.a`, also in the types after it. So
has a value of a generic type of the library: `x.T` for a `List`, `x.size` for a
`BitSet`. A member that the type does not have is `unknownAttribute`. When code that is run for a
type needs a member that a trait of this type asks for and the type lacks, it is
`traitConformance` of the type.
:::

:::readable MojoGrimoire.Comptime.meaningStep MojoGrimoire.Comptime.tyStep
*Definition: expressions and types at compile time.* An expression means the
type, the traits or the declaration that it names, or else its value. A type
may name constants and parameters: `List[T]`, `Array[Int, 2 * n]`,
`SIMD[DType.uint8, n]`, `Self.T`. An expression that starts with a dot, such as `.k` or
`.k.f(x)`, starts with a member of the type that is expected (`startedBy`), a case of an `enum`
included, or is `unknownAttribute`. A
type that leaves a parameter open is `invalidType`, but for the types of
arguments, of parameters and of variables with a first value. As the argument of
another type, or where a type parameter needs a type, it is a `typeMismatch`. A type of the
library with more arguments than it takes is an `arityMismatch` (`checkCount`). An
expression in the place of a type is what the section on types that an expression
picks says (`typeExpression`). The origins of a
struct are kept as written, beside the instance that its other arguments choose. A `Variant` of no
types is a `violatedConstraint`.
:::

:::readable MojoGrimoire.Comptime.valueMember
*Rule: members of a value.* The constants and parameters of a struct are also
members of its values: `x.k` is `Self.k` of the struct of `x`. A value of a type
parameter has none: `x.E` and `x.k` are `unknownAttribute` where `x` has the type
`T: P`, though `T.E` and `T.k` are members of `T`.
:::

```pins
MojoGrimoire.Comptime.valueOf 12343650137214400970

MojoGrimoire.Comptime.headOf 18429911045074759612

MojoGrimoire.Comptime.knownStep 9496515377361188972

MojoGrimoire.Comptime.meaningStep 2787479411989941127

MojoGrimoire.Comptime.memberMeaning 5826728499830551504

MojoGrimoire.Comptime.tyStep 14931221940786582935

MojoGrimoire.Comptime.valueMember 3077451078801404812
```
