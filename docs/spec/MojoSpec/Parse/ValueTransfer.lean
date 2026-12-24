import VersoManual
import MojoGrimoire.Parse.ValueTransfer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Transfers out of values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.literalOfElements MojoGrimoire.Parse.TyEnv.keepsTransferred MojoGrimoire.Parse.TyEnv.transferOf
*Rule: `^` after a value.* Let $`e` be a call that returns a value, or an
operator applied to operands that are not all constants. Then `(e)^` is the value of
$`e`, and `(e)^.x` a member of it. The same holds of a place whose value is
only read, such as that of an `Int`. After a call that returns a reference `^` is
a transfer out of the place that it names, which has no origin of its own
(`transferFromElement`). So is one after a literal of a list or of a
dictionary, and after a constant it is `transferFromConstant`. With a
struct `D` that has an `__add__`:

```
print((D(1) + D(2))^)    # prints D(n=3)
print(D(4)^.n)           # prints 4
var n = 3^               # transferFromConstant
```
:::

```pins
MojoGrimoire.Parse.literalOfElements 10789999932146275544

MojoGrimoire.Parse.TyEnv.keepsTransferred 16316965417818379929

MojoGrimoire.Parse.TyEnv.transferOf 18150218679823760201
```
