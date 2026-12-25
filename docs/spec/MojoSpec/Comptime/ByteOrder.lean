import VersoManual
import MojoGrimoire.Comptime.ByteOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of bytes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.byteOrderCallee
*Rule: the order in brackets.* The order in the brackets of `as_bytes` and
`from_bytes`, as in `as_bytes[endian=.big](x)`, may be a constant or a parameter.
Its type is `Endian`: any other is a `typeMismatch`. Brackets that hold anything
else do not fit the method, as those of `as_bytes[0](x)`.
:::

```pins
MojoGrimoire.Comptime.byteOrderCallee 1043618657065448307
```
