import VersoManual
import MojoGrimoire.Interp.NumberCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.numberResult
*Definition: the value of a function of numbers.* A whole number near a
floating-point value is rounded to the type of that value, in which it is
exact. The digits are a `String`, and a power by a modulus has the type of
its base.
:::

```pins

MojoGrimoire.Interp.numberResult 14480547518770796105
```
