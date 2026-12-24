import VersoManual
import MojoGrimoire.Interp.Memory
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory as bytes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.pointerAddress MojoGrimoire.Interp.byteTy
*Definition: the address in a pointer.* A C function gets the address of a
pointer's target as a number of 64 bits. What it reads and writes there are
bytes.
:::

:::readable MojoGrimoire.Interp.bytesAtOnce MojoGrimoire.Interp.readMemory MojoGrimoire.Interp.writeMemory
*Rule: reading and writing bytes.* The bytes of a value of any type can be read
and replaced, one after the other from an address on. All of them must lie in
memory that is there. A write may fill memory that holds no value yet.
:::

:::readable MojoGrimoire.Interp.readToZero
*Rule: a text of C.* A text of C has no length. It ends before the first zero
byte.
:::

```pins
MojoGrimoire.Interp.pointerAddress 14517268315202125553

MojoGrimoire.Interp.byteTy 4132654518644008816

MojoGrimoire.Interp.bytesAtOnce 10504540263042572491

MojoGrimoire.Interp.readMemory 7428531421052454402

MojoGrimoire.Interp.writeMemory 17079669419803075500

MojoGrimoire.Interp.readToZero 3154451240272781672
```
