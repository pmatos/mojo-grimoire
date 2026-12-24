import VersoManual
import MojoGrimoire.Comptime.Meaning
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What compile-time code means: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.unknownValue MojoGrimoire.Comptime.valueOf MojoGrimoire.Comptime.functionValue
*Definition: the value of an expression.* The value of `e` where the type `t`
is expected is what evaluation gives, converted to `t` as an initializer of a
variable is. Where the values of parameters
are not known, the value is one of which only the normal form is known. A
function is a value too.
:::

:::readable MojoGrimoire.Comptime.applied
*Rule: declarations with arguments in brackets.* `P[3]` is a type, `f[3]` a
function, and `Twice[3]`, for `comptime Twice[n: Int] = 2 * n`, a value.
Arguments in brackets after anything else are an error.
:::

:::readable MojoGrimoire.Comptime.headOf MojoGrimoire.Comptime.memberMeaning MojoGrimoire.Comptime.fieldTypes? MojoGrimoire.Comptime.knownStep
*Rule: names with brackets and members.* A name is looked up in the function,
from the inside out, then among the constants, the structs, the traits and the
functions of the file. What follows it is read from the left. A field of a
constant is a constant: `N.x` makes a value of the field alone, so `N` need not
be copied. The `length` of an array type is its size, and the members of
`reflect[T]` are the questions of the next sections. When code that is run for a
type needs a member that a trait of this type asks for and the type lacks, it is
`traitConformance` of the type.
:::

:::readable MojoGrimoire.Comptime.meaningStep MojoGrimoire.Comptime.tyStep
*Definition: expressions and types at compile time.* An expression means the
type, the traits or the declaration that it names, or else its value. A type
may name constants and parameters: `List[T]`, `Array[Int, 2 * n]`,
`SIMD[DType.uint8, n]`, `Self.T`. A member written with a dot alone, `.k`, is that
of the type that is expected, a case of an `enum` included, or
`unknownAttribute`. A
struct with parameters needs them all in a type, but the type of an initialized
variable, `var b: Box = Box(1)`, may leave them out.
:::

```pins
MojoGrimoire.Comptime.unknownValue 6104400488838238890

MojoGrimoire.Comptime.valueOf 13681006184967221207

MojoGrimoire.Comptime.functionValue 13921283171638293354

MojoGrimoire.Comptime.applied 2404609830218241402

MojoGrimoire.Comptime.headOf 5613210454821232320

MojoGrimoire.Comptime.memberMeaning 12028562878893530241

MojoGrimoire.Comptime.knownStep 15911570436201397246

MojoGrimoire.Comptime.meaningStep 2826303449667042130

MojoGrimoire.Comptime.tyStep 12819593994896009435

MojoGrimoire.Comptime.fieldTypes? 13501067356709359151
```
