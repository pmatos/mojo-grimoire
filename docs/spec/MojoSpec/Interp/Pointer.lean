import VersoManual
import MojoGrimoire.Interp.Pointer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Pointers" =>

:::moduleDocs
:::

A pointer holds no value of its own, so its target is read and written where it
lies.

:::readable MojoGrimoire.Interp.newMemory MojoGrimoire.Interp.freeMemory
*Definition: memory of the program's own.* `alloc` makes places that hold no value.
Reading one before it is written stops the run. Memory that was given back has
no places, so a later use of a pointer to it stops the run too.
:::

:::readable MojoGrimoire.Interp.ValueSteps MojoGrimoire.Interp.pointerRun MojoGrimoire.Interp.pointerCall
*Rule: the methods.* A call of a method of a pointer evaluates the arguments
and then gives its result. Two pointers are equal when they have the same
address.

- `p.unsafe_write(v)` moves `v` to the target, and `p.unsafe_store(v)` stores a number there.
  They destroy nothing, so a value that was there is lost.
- `p.unsafe_take_pointee()` moves the value out and leaves none. A type with a
  move initializer runs it each time.
  `p.unsafe_deinit_pointee()` destroys it. `p.unsafe_load()` reads a number.
- With a width, `unsafe_load` and `unsafe_store` read and write that many
  numbers from the target on, each at its own address.
- `Span(unsafe_ptr=p, length=n)` is a view of $`n` elements from the target
  of `p` on. With $`n = 0` it needs no memory.
- A cast of a pointer leaves its address as it is.
:::

:::readable MojoGrimoire.Interp.shownBytesName MojoGrimoire.Interp.shownPointer
*Rule: a pointer to the bytes of a view.* `v.unsafe_ptr()` leads to the bytes that $`v` shows. In a
`StaticString` a byte 0 follows them. The address of such a byte is outside the subset, and so
is a comparison of two of these pointers.
:::

```pins
MojoGrimoire.Interp.newMemory 9272987291993292189

MojoGrimoire.Interp.freeMemory 591925673500383179

MojoGrimoire.Interp.ValueSteps 2763794302852336570

MojoGrimoire.Interp.pointerRun 9158534276961404869

MojoGrimoire.Interp.pointerCall 17055418269512199376

MojoGrimoire.Interp.shownBytesName 862422530692876954

MojoGrimoire.Interp.shownPointer 4116596436696541583
```
