import VersoManual
import MojoGrimoire.Comptime.Meaning
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What compile-time code means: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeMark MojoGrimoire.Comptime.madeInit MojoGrimoire.Comptime.makeStruct MojoGrimoire.Comptime.shownField?
*Definition: values of structs.* A value of a struct at compile time is that
of its fields. To make it, no initializer of the program runs.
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

MojoGrimoire.Comptime.madeMark 9645416637153815469

MojoGrimoire.Comptime.madeInit 17735497745718063843

MojoGrimoire.Comptime.makeStruct 13046006543319127104

MojoGrimoire.Comptime.shownField? 13151123624387481665

MojoGrimoire.Comptime.literalText? 12015304527320906478

MojoGrimoire.Comptime.unknownValue 12401659971128880467

MojoGrimoire.Comptime.valueOf 11965271589588478838

MojoGrimoire.Comptime.functionValue 12740714045942353144

MojoGrimoire.Comptime.sizeOf 14886071694784537195

MojoGrimoire.Comptime.applied 11886371057445102862

MojoGrimoire.Comptime.headOf 13912312098473387964

MojoGrimoire.Comptime.memberMeaning 4817953787825844010

MojoGrimoire.Comptime.knownStep 16850077701836152046

MojoGrimoire.Comptime.meaningStep 13817654790469344370

MojoGrimoire.Comptime.tyStep 11561874496597695486
```
