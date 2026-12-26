import VersoManual
import MojoGrimoire.Parse.PackedTuple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Tuples of any types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.packedGenerics MojoGrimoire.Parse.packedTypes? MojoGrimoire.Parse.tupleMisfit?
*Rule: `Tuple[*Ts]`.* It is the type of a tuple whose elements have the types that the
parameter `*Ts` stands for. `*Ts` must be all that the brackets hold: `Tuple[Int, *Ts]` is
`badUnpack`. A tuple type is known whole or not at all, so `Tuple[Int, _]` is
`arityMismatch`:
```
def f[*Ts: Movable](x: Tuple[*Ts]) -> Int:
    return len(Ts)

f((1, "a"))  # Ts is Int, String
```
`Variant[*Ts]` is written in the same way, for a variant of one of these types.
:::

:::readable MojoGrimoire.Parse.unpacksArgument MojoGrimoire.Parse.packedArgs MojoGrimoire.Parse.packedTuple
*Definition: how it is read.* The brackets after `Tuple` or `Variant` are read so when `*` stands
before one of the arguments. After it stands the name of a parameter, and `Tuple[*_]` is an error of
syntax. `Tuple[...]` is `Tuple`, a tuple of any types, and `Variant[...]` is `Variant`. `Variant[]`
is a type of its own, a variant that holds nothing.
:::

```pins

MojoGrimoire.Parse.packedTypes? 4665045538746206491

MojoGrimoire.Parse.tupleMisfit? 13476010887059312304

MojoGrimoire.Parse.unpacksArgument 252851426883562877

MojoGrimoire.Parse.packedArgs 15802094216377604745

MojoGrimoire.Parse.packedTuple 2388417509561062530

MojoGrimoire.Parse.packedGenerics 13058956802683292777
```
