import VersoManual
import MojoGrimoire.Parse.PackedTuple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Tuples of any types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.packedTypes? MojoGrimoire.Parse.tupleMisfit?
*Rule: `Tuple[*Ts]`.* It is the type of a tuple whose elements have the types that the
parameter `*Ts` stands for. `*Ts` must be all that the brackets hold: `Tuple[Int, *Ts]` is
`badUnpack`. A tuple type is known whole or not at all, so `Tuple[Int, _]` is
`arityMismatch`:
```
def f[*Ts: Movable](x: Tuple[*Ts]) -> Int:
    return len(Ts)

f((1, "a"))  # Ts is Int, String
```
:::

:::readable MojoGrimoire.Parse.unpacksArgument MojoGrimoire.Parse.packedArgs MojoGrimoire.Parse.packedTuple
*Definition: how it is read.* The brackets after `Tuple` are read so when `*` stands
before one of the arguments. `Tuple[...]` is `Tuple`, a tuple of any types.
:::

```pins

MojoGrimoire.Parse.packedTypes? 3889243442112966487

MojoGrimoire.Parse.tupleMisfit? 13476010887059312304

MojoGrimoire.Parse.unpacksArgument 252851426883562877

MojoGrimoire.Parse.packedArgs 1250311862171564863

MojoGrimoire.Parse.packedTuple 8109684047434374173
```
