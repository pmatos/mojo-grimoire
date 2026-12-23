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

:::readable MojoGrimoire.Comptime.literalText? MojoGrimoire.Comptime.unknownValue MojoGrimoire.Comptime.valueOf MojoGrimoire.Comptime.functionValue
*Definition: the value of an expression.* The value of `e` where the type `t`
is expected is what evaluation gives, converted to `t` as an initializer of a
variable is. A string literal, or several joined with `+`, is a value of
`StaticString`, and no computed string is one. Where the values of parameters
are not known, the value is one of which only the normal form is known. A
function is a value too.
:::

:::readable MojoGrimoire.Comptime.sizeOf MojoGrimoire.Comptime.applied
*Rule: declarations with arguments in brackets.* `P[3]` is a type, `f[3]` a
function, and `Twice[3]`, for `comptime Twice[n: Int] = 2 * n`, a value. The size
of an array may be any value of type `Int`, and two arrays have one type when
the sizes have one normal form. Arguments in brackets after anything else are
an error.
:::

:::readable MojoGrimoire.Comptime.headOf MojoGrimoire.Comptime.memberMeaning MojoGrimoire.Comptime.knownStep
*Rule: names with brackets and members.* A name is looked up in the function,
from the inside out, then among the constants, the structs, the traits and the
functions of the file. What follows it is read from the left. A field of a
constant is a constant: `N.x` makes a value of the field alone, so `N` need not
be copied.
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

MojoGrimoire.Comptime.literalText? 6004532326584160982

MojoGrimoire.Comptime.unknownValue 5715712671574990365

MojoGrimoire.Comptime.valueOf 13681006184967221207

MojoGrimoire.Comptime.functionValue 13921283171638293354

MojoGrimoire.Comptime.sizeOf 5558392393760718409

MojoGrimoire.Comptime.applied 10556872211691134640

MojoGrimoire.Comptime.headOf 17682802552757261879

MojoGrimoire.Comptime.memberMeaning 7566845523613508169

MojoGrimoire.Comptime.knownStep 14905462658443916862

MojoGrimoire.Comptime.meaningStep 10763275435655861045

MojoGrimoire.Comptime.tyStep 13517691323361982597

MojoGrimoire.Comptime.runsDestructor 5611597257370822122
```
