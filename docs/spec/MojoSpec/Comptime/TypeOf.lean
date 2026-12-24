import VersoManual
import MojoGrimoire.Comptime.TypeOf
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of an expression: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.typeOfOperands MojoGrimoire.Comptime.typeOfMeaning MojoGrimoire.Comptime.literalPlace? MojoGrimoire.Comptime.boundMethod?
*Rule: `type_of(e)`.* It is the type that `e` has where it stands. `e` does not
run, so it prints nothing and changes nothing, and it is not a use: a variable
in it needs no value, and may have been moved away. In a signature, `e` may name
the parameters before it. The type of a type, `type_of(Int)`, is one that no
value of the program has. `type_of` takes one expression, or it is
`arityMismatch`, and a method that is not called is `unsupportedBoundMethod`.
:::

:::readable MojoGrimoire.Comptime.errorOf
*Rule: the errors of `e`.* `e` is checked as if it stood there alone: its names,
the types of its operands, and what it may do to the variables that it names. Its error comes before those of
the value beside it, as in `var y: type_of(e) = v`.
:::

```pins

MojoGrimoire.Comptime.typeOfOperands 1055279082788786791

MojoGrimoire.Comptime.typeOfMeaning 12539027971075850838

MojoGrimoire.Comptime.boundMethod? 17599802744758107291

MojoGrimoire.Comptime.errorOf 16930709031564667512

MojoGrimoire.Comptime.literalPlace? 3842519330983409748
```
