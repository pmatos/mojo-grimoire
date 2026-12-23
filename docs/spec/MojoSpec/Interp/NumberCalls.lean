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

```pins

MojoGrimoire.Interp.numberResult 5457098559967727405
```
