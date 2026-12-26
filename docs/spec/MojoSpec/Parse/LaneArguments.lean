import VersoManual
import MojoGrimoire.Parse.LaneArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets of operations on vectors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.LaneArg MojoGrimoire.Parse.laneArg? MojoGrimoire.Parse.laneArgs? MojoGrimoire.Parse.laneArgAt MojoGrimoire.Parse.laneNumber MojoGrimoire.Parse.laneType
*Definition: arguments in brackets.* An argument in the brackets of a method or
a function on vectors is an integer, a member of `DType`, which may be written
with a dot alone, `.int8`, or an order of bytes, `.big` or `.little`. It stands for the parameter at its position, or for
the one that it names.
:::

:::readable MojoGrimoire.Parse.greatestFirst?
*Rule: the order of the bytes of a number.* `x.as_bytes()` and `T.from_bytes(bs)`, for a number or
a vector, take the order of the bytes in brackets and by its name,
`x.as_bytes[endian=.big]()`. Without brackets the least byte comes first. Neither is a
method of a literal, nor of a `Bool`, and the bytes of boolean scalars, or an
order that is a number, have no meaning here.
:::

```pins
MojoGrimoire.Parse.LaneArg 729436770910082211

MojoGrimoire.Parse.laneArg? 8466081181089523575

MojoGrimoire.Parse.laneArgs? 18391777008806289616

MojoGrimoire.Parse.laneArgAt 7895870605190729089

MojoGrimoire.Parse.laneNumber 15287690070938214763

MojoGrimoire.Parse.laneType 10702785889952012171

MojoGrimoire.Parse.greatestFirst? 13679684204847755816
```
