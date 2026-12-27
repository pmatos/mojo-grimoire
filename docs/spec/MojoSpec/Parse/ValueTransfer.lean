import VersoManual
import MojoGrimoire.Parse.ValueTransfer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Transfers out of values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.literalOfElements MojoGrimoire.Parse.TyEnv.standsForPlaces MojoGrimoire.Parse.TyEnv.placesInTuple MojoGrimoire.Parse.TyEnv.placeless MojoGrimoire.Parse.TyEnv.keepsTransferred MojoGrimoire.Parse.TyEnv.refersToValue MojoGrimoire.Parse.TyEnv.untypedBraces MojoGrimoire.Parse.TyEnv.transferOf
*Rule: `^` after a value.* Let $`e` be a call that returns a value, or an
operator applied to operands that are not all constants. Then `(e)^` is the value of
$`e`, and `(e)^.x` a member of it. The same holds of a place whose value is
only read, such as that of an `Int`. After a call that returns a reference `^` is
a transfer out of the place that it names, which has no origin of its own
(`transferFromElement`). So is one after the name of a `ref`, also when that refers to a
fresh value, as after `ref r = make()`. So is one after a literal in brackets or braces, also when the braces alone
have no type, as `{}`, and one after a
tuple whose elements are all places that may change, as in `(x, y)^`, or that has no element. Any
other tuple is a value. After a constant it is `transferFromConstant`. With a
struct `D` that has an `__add__`:

```
print((D(1) + D(2))^)    # prints D(n=3)
print(D(4)^.n)           # prints 4
var n = 3^               # transferFromConstant
```
:::

```pins
MojoGrimoire.Parse.literalOfElements 10789999932146275544

MojoGrimoire.Parse.TyEnv.keepsTransferred 65271315338141008

MojoGrimoire.Parse.TyEnv.transferOf 8831316439741439060

MojoGrimoire.Parse.TyEnv.standsForPlaces 2913765909587577774

MojoGrimoire.Parse.TyEnv.placesInTuple 5811835627769571431

MojoGrimoire.Parse.TyEnv.placeless 12476014738733114331

MojoGrimoire.Parse.TyEnv.refersToValue 13531700835112654188

MojoGrimoire.Parse.TyEnv.untypedBraces 9622306963455935804
```
