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

:::readable MojoGrimoire.Comptime.constantCallee?
*Rule: constants in the brackets of a method.* The number in the brackets of a method
of vectors, as in `v.slice[n]()`, or of one that reads or writes them in memory, as in
`p.unsafe_load[n]()`, and the order above are known when the program is
compiled, so each value makes a method of its own. A program may declare a struct
with a method of the same name, whose brackets are then read by the rules of its
declaration.
:::

```pins
MojoGrimoire.Comptime.constantCallee? 17011444826360044306

MojoGrimoire.Comptime.byteOrderCallee 1043618657065448307
```
