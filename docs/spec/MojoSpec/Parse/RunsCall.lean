import VersoManual
import MojoGrimoire.Parse.RunsCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands that run a call: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placeRunsCall MojoGrimoire.Parse.exprRunsCall MojoGrimoire.Parse.anyRunsCall
*Definition: running a call.* An expression runs a call when it, or an
operand or an index in it, is a call of a function, a method or an
initializer. A subscript and an operator of a struct are calls too, and so is
a place reached through `[]` alone. A variable, a literal and what is made of
those by the operators of numbers run none.
:::

```pins

MojoGrimoire.Parse.placeRunsCall 4220768538867406399

MojoGrimoire.Parse.exprRunsCall 10413759150024202468

MojoGrimoire.Parse.anyRunsCall 3700036221347523856
```
