import VersoManual
import MojoGrimoire.Comptime.Meaning
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What compile-time code means: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.shownField?
*Definition: a field of a value.* A value of compile time that shows its fields
gives each of them.
:::

:::readable MojoGrimoire.Comptime.unknownValue MojoGrimoire.Comptime.valueOf
*Definition: the value of an expression.* The value of `e` where the type `t`
is expected is what evaluation gives, converted to `t` as an initializer of a
variable is. Where the values of parameters
are not known, the value is one of which only the normal form is known. A
function is a value too.
:::

:::readable MojoGrimoire.Comptime.headOf MojoGrimoire.Comptime.memberKey MojoGrimoire.Comptime.memberMeaning MojoGrimoire.Comptime.appliesKnown MojoGrimoire.Comptime.placeTy MojoGrimoire.Comptime.fieldTypes? MojoGrimoire.Comptime.knownStep
*Rule: names with brackets and members.* A name is looked up in the function,
from the inside out, then among the constants, the structs, the traits and the
functions of the file. What follows it is read from the left. When several
functions share a name, brackets after it name one that has parameters in
brackets: `f[Int]`. A field of a
constant is a constant: `N.x` makes a value of the field alone, so `N` need not
be copied. The number in `Array[T, n]`, `StaticTuple[T, n]`,
`IndexList[n]` and `BitSet[n]` is a constant.
A number or a vector `x` has the constants `x.dtype`, a `DType`, and
`x.length`, whatever value `x` has. A `DType` has no such members.
The `length` of an array type is its size, and the members of `reflect[T]` are
the questions of the next sections.

An argument `x`
of an open type has each parameter of it as `x.a`, also in the types after it. So
has a value of a generic type of the library: `x.T` for a `List`, `x.size` for a
`BitSet`. A member that the type does not have is `unknownAttribute`.
:::

:::readable MojoGrimoire.Comptime.meaningStep MojoGrimoire.Comptime.elementTy MojoGrimoire.Comptime.tyStep
*Definition: expressions and types at compile time.* An expression means the
type, the traits or the declaration that it names, or else its value. A type
may name constants and parameters: `List[T]`, `Array[Int, 2 * n]`,
`SIMD[DType.uint8, n]`, `Self.T`. A member written with a dot alone, `.k`, is that
of the type that is expected, a case of an `enum` included, or
`unknownAttribute`. A
type that leaves a parameter open is `invalidType`, but for the types of
arguments, of parameters and of variables with a first value. As the argument of
another type, or where a type parameter needs a type, it is a `typeMismatch`. The origins of a
struct are kept as written, beside the instance that its other arguments choose.
:::

```pins
MojoGrimoire.Comptime.shownField? 16134918015088402652

MojoGrimoire.Comptime.unknownValue 6104400488838238890

MojoGrimoire.Comptime.valueOf 15489646729635910200

MojoGrimoire.Comptime.headOf 11487119198390308102

MojoGrimoire.Comptime.memberMeaning 12564994073450476349

MojoGrimoire.Comptime.knownStep 7443621555930470540

MojoGrimoire.Comptime.meaningStep 6172591132654667114

MojoGrimoire.Comptime.knownStep 7904928950053793901

MojoGrimoire.Comptime.meaningStep 3573495722926813661

MojoGrimoire.Comptime.tyStep 14836895445486121367


MojoGrimoire.Comptime.fieldTypes? 13501067356709359151



MojoGrimoire.Comptime.memberKey 13573109357443811778

MojoGrimoire.Comptime.placeTy 9757456465056725437

MojoGrimoire.Comptime.elementTy 6531360421520353872

MojoGrimoire.Comptime.appliesKnown 825170669434358500
```
