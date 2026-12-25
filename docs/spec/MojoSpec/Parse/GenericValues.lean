import VersoManual
import MojoGrimoire.Parse.GenericValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Generic functions as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.writtenArgument MojoGrimoire.Parse.genericValue? MojoGrimoire.Parse.instanceValue?
*Definition: a generic function as a value.* For a generic function `g` that no
variable hides, `g[A]` and `g[A, B]` are values: the instance that a call
`g[A](…)` runs, of the function type of that instance. The type arguments fill the
type parameters as in a call, by position or by keyword.
:::

:::readable MojoGrimoire.Parse.instanceBase MojoGrimoire.Parse.methodBase
*Rule: members and brackets of a function.* A function has no members, whether its type
arguments are written or not, so `g[Int].x` is an error of the name `g[Int]`.
Brackets after a method, `s.m[3]`, give its parameters, so for a method without any they are
an error of the method and not a subscript of a value.
:::

```pins

MojoGrimoire.Parse.writtenArgument 591499626569050071

MojoGrimoire.Parse.genericValue? 9952977971257196865

MojoGrimoire.Parse.instanceValue? 893277299596010694

MojoGrimoire.Parse.instanceBase 12272067123374597952

MojoGrimoire.Parse.methodBase 15577221613691190687
```
