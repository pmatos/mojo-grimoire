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

:::readable MojoGrimoire.Interp.pointees MojoGrimoire.Interp.copyMemory MojoGrimoire.Interp.fillMemory MojoGrimoire.Interp.compareMemory
*Rule: blocks of memory.* These work on $`n` values of the type of the pointer:

- a copy of memory runs no initializer. It copies what holds no value yet too, and the
  two parts may overlap;
- a fill sets each byte. Zero bytes make a value of a type with fields;
- a comparison gives -1, 0 or 1 by the first numbers that differ. These are numbers of
  four bytes without a sign where the size of a value is a multiple of four, and single
  bytes otherwise. So -1 comes after 1, and 256 after 1.
:::

:::readable MojoGrimoire.Interp.ValueSteps MojoGrimoire.Interp.viewFrom MojoGrimoire.Interp.pointerRun MojoGrimoire.Interp.pointerCall
*Rule: the methods.* A call of a method of a pointer evaluates the arguments
and then gives its result. Two pointers are equal when they have the same
address.

- `p.unsafe_write(v)` moves `v` to the target, and `p.unsafe_store(v)` stores a number there.
  They destroy nothing, so a value that was there is lost.
- `p.unsafe_take_pointee()` moves the value out and leaves none. A type with a
  move initializer runs it each time.
  `p.unsafe_deinit_pointee()` destroys it. `p.unsafe_load()` reads a number.
- `p.unsafe_free()` gives the memory back and destroys no value in it.
- With a width, `unsafe_load` and `unsafe_store` read and write that many
  numbers from the target on, each at its own address.
- `Span(unsafe_ptr=p, length=n)` is a view of $`n` elements from the target
  of `p` on. With $`n = 0` it needs no memory. The view of the bytes of a text for C
  goes up to its zero byte.
- A cast of a pointer leaves its address as it is.
- The text of a pointer is its address (`addressText`).
:::

:::readable MojoGrimoire.Interp.spreadLanes
*Rule: places with gaps.* The methods with a stride and those with a vector of offsets read or write one lane after the
other. So where two lanes have the same place, the last one stays. A lane that the mask leaves out is not written. When
it would be read, the vector has the lane of `default` there, or 0.
:::

:::readable MojoGrimoire.Interp.elementPointer
*Rule: a pointer to an element.* `xs.unsafe_ptr()` leads to the first element of a list or an array, to
the first one that a view shows, or to the first byte of a String. `xs._storage_ptr()` of a list leads to the first
element too, and `xs._unsafe_next_uninit_ptr()` to the place behind the last.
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

MojoGrimoire.Interp.pointerRun 10957230423622649543

MojoGrimoire.Interp.pointerCall 17055418269512199376

MojoGrimoire.Interp.shownBytesName 862422530692876954

MojoGrimoire.Interp.shownPointer 4116596436696541583

MojoGrimoire.Interp.pointees 8477838180355677439

MojoGrimoire.Interp.copyMemory 11647809584283908939

MojoGrimoire.Interp.fillMemory 14005016853209425013

MojoGrimoire.Interp.compareMemory 8251732428490885164

MojoGrimoire.Interp.elementPointer 9772734241012867697

MojoGrimoire.Interp.viewFrom 12715025641594763482

MojoGrimoire.Interp.spreadLanes 3027388355712511075
```
