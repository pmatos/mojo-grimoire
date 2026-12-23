import VersoManual
import MojoGrimoire.Interp.NumberCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.numberResult
*Definition: the value of a function of numbers.* A function of
floating-point numbers is computed exactly and rounded once to their type. The
digits are a `String`, a function of the bits of an integer has a result of its
type, and a power by a modulus has the type of
its base.
:::

:::readable MojoGrimoire.Interp.stopCode?
*Definition: the end of the program.* The function that ends the program gives
no value but a code, its argument.
:::

```pins

MojoGrimoire.Interp.numberResult 5457098559967727405

MojoGrimoire.Interp.stopCode? 3172077726084565445
```
