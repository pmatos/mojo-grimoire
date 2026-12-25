import VersoManual
import MojoGrimoire.Parse.AllocationSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory of the program's own" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.layoutTy MojoGrimoire.Parse.allocationTy MojoGrimoire.Parse.thinTy MojoGrimoire.Parse.memoryNames
*Definition: the types.* `Layout[T]` asks for memory for values of the type
$`T`, `Allocation[T]` is such memory, and `ThinAllocation[T]` such memory without its size.
:::

:::readable MojoGrimoire.Parse.layoutSource MojoGrimoire.Parse.writtenLayoutSource MojoGrimoire.Parse.layoutDecl
*Rule: a request.* `len(l)` is the number of places that the request `l` asks for.
It is written as `Layout[SIMD[DType.int, 1], alignment=8](length=3)`, with the number
that the address of a value of the type is a multiple of. A request for values of a
type with arguments of its own cannot be written here. A request is copied
implicitly, and passes in registers.
:::

:::readable MojoGrimoire.Parse.allocationSource MojoGrimoire.Parse.allocationDecl
*Rule: memory.* An `Allocation` is moved and never copied. No value of this type can
be destroyed, so a program must give each one away on every path, by `dealloc` or
by `unsafe_leak`.

- `len(a)` is the number of places and `a.layout()` the request that they were made
  for.
- `a.unsafe_ptr()` points to the first place. Its origin is `a`, so it cannot be
  used once `a` is given away.
- `a^.unsafe_leak()` gives a pointer to the first place whose origin is
  `MutUntrackedOrigin`, and the memory stays.
- `a^.into_thin()` gives the memory to a `ThinAllocation`.

Both types of memory pass in registers.
:::

:::readable MojoGrimoire.Parse.thinSource MojoGrimoire.Parse.thinDecl
*Rule: memory without its size.* A `ThinAllocation` holds only where its memory starts, so it
passes in registers. It has `unsafe_ptr` and `unsafe_leak` too, and must be given away as well. `dealloc` does not take
one: `t^.unsafe_with_layout(l)` makes an `Allocation` of it, for the request $`l`
that it was made with.
:::

:::readable MojoGrimoire.Parse.allocSource MojoGrimoire.Parse.deallocSource
*Rule: asking and giving back.* `alloc(l)` gives memory with the places that `l`
asks for, and no value in them. `dealloc(a^)` gives it back. It destroys no
value that is still there, so the program must have ended each before.
:::

```pins
MojoGrimoire.Parse.layoutTy 4291789093764817060

MojoGrimoire.Parse.allocationTy 3044408077376120874

MojoGrimoire.Parse.memoryNames 8271367291170183349

MojoGrimoire.Parse.layoutSource 10699360872840055589

MojoGrimoire.Parse.writtenLayoutSource 9062646390138329493

MojoGrimoire.Parse.layoutDecl 7318270027786290425

MojoGrimoire.Parse.allocationSource 5304343575244162530

MojoGrimoire.Parse.allocationDecl 13985588533423359118

MojoGrimoire.Parse.allocSource 11758420672638544251

MojoGrimoire.Parse.deallocSource 9483166443942463032

MojoGrimoire.Parse.thinTy 9762236420645962602

MojoGrimoire.Parse.thinSource 8399598209643544105

MojoGrimoire.Parse.thinDecl 16854032659013330711
```
