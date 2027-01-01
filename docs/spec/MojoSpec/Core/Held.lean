import VersoManual
import MojoGrimoire.Core.Held
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Structs with origin parameters" =>

:::moduleDocs
:::

A struct that holds a pointer or a view names its origin by a parameter:

```
struct V[o: Origin]:
    var p: Pointer[Int, Self.o]
    var s: Span[Int, Self.o]
```

:::readable MojoGrimoire.Core.HeldOrigin MojoGrimoire.Core.heldName MojoGrimoire.Core.heldParts MojoGrimoire.Core.heldStruct
*Definition: the type of a value with origins.* The type `V[origin_of(a)]` has
the struct `V` and one origin for each origin parameter. It also says for each
whether a pointer with the origin can change its target. Two values of the
struct have the same type only when these agree.
:::

:::readable MojoGrimoire.Core.heldMark MojoGrimoire.Core.heldSlotStart MojoGrimoire.Core.heldText MojoGrimoire.Core.heldPart MojoGrimoire.Core.heldStep MojoGrimoire.Core.heldEscapes MojoGrimoire.Core.escapeHeld

MojoGrimoire.Core.heldSlotStart 13554096326716220815
*Definition: the name of such a type.* The name of the type is that of the
struct with a text for the origins after it, which no name in a program can
have. The origin parameter that a type of the library has for an origin in what it holds
has a name that no program can write either.
:::

:::readable MojoGrimoire.Core.heldText? MojoGrimoire.Core.heldPart? MojoGrimoire.Core.heldStep? MojoGrimoire.Core.unescapeHeld
*Definition: the origins in a name.* The text after the struct's name gives the
origins back.
:::

:::readable MojoGrimoire.Core.namedReceiver
*Definition: the struct that a call names.* `V[origin_of(a)].m(x)` names the struct with its origins, and `V[_].m(x)`
names `V` alone, as `V.m(x)` does.
:::

:::readable MojoGrimoire.Core.isOwn
*Definition: values of one struct.* The methods and the initializers of a struct
belong to its values with any origins.
:::

```pins
MojoGrimoire.Core.HeldOrigin 16184487145152009613

MojoGrimoire.Core.heldName 4838399666787362335

MojoGrimoire.Core.heldParts 3332040624458947188

MojoGrimoire.Core.heldStruct 16899633178449841587

MojoGrimoire.Core.heldMark 16843647485997260246

MojoGrimoire.Core.heldText 4922946133186465561

MojoGrimoire.Core.heldPart 2745921037577457199

MojoGrimoire.Core.heldStep 15566161771910193270

MojoGrimoire.Core.heldEscapes 180393002718099281

MojoGrimoire.Core.escapeHeld 3434845338626317502

MojoGrimoire.Core.heldText? 9019273278619741225

MojoGrimoire.Core.heldPart? 7242618340595272960

MojoGrimoire.Core.heldStep? 10171353934378098003

MojoGrimoire.Core.unescapeHeld 16871691547026034355

MojoGrimoire.Core.isOwn 12739062999316658801

MojoGrimoire.Core.namedReceiver 284369575173998915
```
