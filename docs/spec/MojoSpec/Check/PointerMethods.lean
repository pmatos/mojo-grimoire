import VersoManual
import MojoGrimoire.Check.PointerMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of a pointer" =>

:::moduleDocs
:::

`Pointer(to=p)` makes a pointer to the value in the place `p`, and `p[]` is the
place that the pointer `p` points to.

:::readable MojoGrimoire.Check.pointerMaker MojoGrimoire.Check.pointerTo MojoGrimoire.Check.pointerMakerSig
*Rule: making a pointer.* `Pointer(to=p)` takes any place. The pointer has the
origin of the place and can change its target when the place can change. It does
not copy the value.
:::

:::readable MojoGrimoire.Check.offsetPlace MojoGrimoire.Check.pointeeMethod MojoGrimoire.Check.anyPointer MojoGrimoire.Check.pointerMethod
*Definition: the methods.* These are the methods of a pointer to a value of
type $`T`:

- `p[]` is the place of the target, and `p[i]` the place $`i` values further;
- `p.unsafe_offset(i)` and `p + i` give a pointer with the same type;
- `p - q` gives the number of values between two targets;
- `p.as_imm()` gives a pointer with the same origin that only reads;
- `p.copy()` gives the same pointer;
- the six comparisons compare the places of two pointers, whatever their
  origins.
:::

```pins
MojoGrimoire.Check.pointerMaker 12219713390485648566

MojoGrimoire.Check.pointerTo 11412819247209104617

MojoGrimoire.Check.pointerMakerSig 4094004366792377180

MojoGrimoire.Check.offsetPlace 4381344674726967185

MojoGrimoire.Check.pointeeMethod 9725998436309865837

MojoGrimoire.Check.anyPointer 4824783980437356136

MojoGrimoire.Check.pointerMethod 9885376852579600434
```
