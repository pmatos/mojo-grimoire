import VersoManual
import MojoGrimoire.Comptime.UnknownValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that are not known" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.unknownValue
*Definition: a value that is not known.* In code whose parameters have no values, an
expression is computed no further than its normal form. Its type is found, and any
error in it is an error of the declaration.
:::

```pins
MojoGrimoire.Comptime.unknownValue 6104400488838238890
```
