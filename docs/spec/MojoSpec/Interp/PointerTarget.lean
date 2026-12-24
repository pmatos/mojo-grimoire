import VersoManual
import MojoGrimoire.Interp.PointerTarget
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pointer points to" =>

:::moduleDocs
:::

A pointer made of a place points to that place. One made of a number points to
the address, wherever that leads when the pointer is used.

:::readable MojoGrimoire.Interp.addressWord MojoGrimoire.Interp.pointee MojoGrimoire.Interp.PointerTarget.number
*Definition: the target.* `p[]` is the place that the pointer holds, or the one
that its address leads to. An address is a number of 64 bits, so a negative
one stands for that number plus $`2^{64}`.
:::

:::readable MojoGrimoire.Interp.PointerTarget.offset MojoGrimoire.Interp.PointerTarget.distance MojoGrimoire.Interp.PointerTarget.order
*Definition: moving a pointer.* A pointer to a value of type $`T`, moved by
$`k`, points $`k` times the size of $`T` further. From the element $`i` of a
list or an array, that is the element $`i + k`. The distance between two
pointers is the difference of their addresses, divided by the size of $`T`.
The order of two pointers is that of their addresses.
:::

```pins
MojoGrimoire.Interp.addressWord 12118033541424932011

MojoGrimoire.Interp.pointee 15842530239039799621

MojoGrimoire.Interp.PointerTarget.number 16099115477822066408

MojoGrimoire.Interp.PointerTarget.offset 11488902968764648192

MojoGrimoire.Interp.PointerTarget.distance 14106796740838893186

MojoGrimoire.Interp.PointerTarget.order 9806792472408224917
```
