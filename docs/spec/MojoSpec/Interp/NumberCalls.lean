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
digits are a `String`, and a power by a modulus has the type of
its base.
:::

```pins

MojoGrimoire.Interp.numberResult 17844099766173023081
```
