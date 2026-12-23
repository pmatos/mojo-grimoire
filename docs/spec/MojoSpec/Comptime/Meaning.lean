import VersoManual
import MojoGrimoire.Comptime.Meaning
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What compile-time code means: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeInit MojoGrimoire.Comptime.runsDestructor MojoGrimoire.Comptime.makeStruct MojoGrimoire.Comptime.shownField?
*Definition: values of structs.* A value of a struct at compile time is that
of its fields. To make it, no initializer of the program runs. When it dies, its
destructor runs as that of any other value.
:::

:::readable MojoGrimoire.Comptime.unknownValue MojoGrimoire.Comptime.valueOf MojoGrimoire.Comptime.functionValue
*Definition: the value of an expression.* The value of `e` where the type `t`
is expected is what evaluation gives, converted to `t` as an initializer of a
variable is. A string literal, or several joined with `+`, is a value of
`StaticString`, and no computed string is one. Where the values of parameters
are not known, the value is one of which only the normal form is known. A
function is a value too.
:::

:::readable MojoGrimoire.Comptime.applied
*Rule: declarations with arguments in brackets.* `P[3]` is a type, `f[3]` a
function, and `Twice[3]`, for `comptime Twice[n: Int] = 2 * n`, a value. Arguments in brackets after anything else are
an error.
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
may name constants and parameters: `List[T]`, `Array[Int, 2 * n]`, `Self.T`. A
struct with parameters needs them all in a type, but the type of an initialized
variable, `var b: Box = Box(1)`, may leave them out.
:::

```pins
MojoGrimoire.Comptime.madeInit 7272636663410961749

MojoGrimoire.Comptime.makeStruct 543160813105142829

MojoGrimoire.Comptime.shownField? 16134918015088402652

MojoGrimoire.Comptime.unknownValue 5715712671574990365

MojoGrimoire.Comptime.valueOf 8594337214931205149

MojoGrimoire.Comptime.functionValue 13921283171638293354

MojoGrimoire.Comptime.applied 2404609830218241402

MojoGrimoire.Comptime.headOf 5613210454821232320

MojoGrimoire.Comptime.memberMeaning 12028562878893530241

MojoGrimoire.Comptime.knownStep 3433273327213341188

MojoGrimoire.Comptime.meaningStep 18250910956025408849

MojoGrimoire.Comptime.tyStep 3399085587199660870

MojoGrimoire.Comptime.runsDestructor 5611597257370822122

MojoGrimoire.Comptime.fieldTypes? 13501067356709359151
```
