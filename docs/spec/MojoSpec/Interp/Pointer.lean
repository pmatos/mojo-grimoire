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

:::readable MojoGrimoire.Interp.pointerRun MojoGrimoire.Interp.pointerCall
*Rule: the methods.* A call of a method of a pointer evaluates the arguments
and then gives its result. Two pointers are equal when they have the same
address.

- `p.unsafe_write(v)` and `p.unsafe_store(v)` put `v` at the target. They destroy nothing, so a value
  that was there is lost.
- `p.unsafe_take_pointee()` moves the value out and leaves none.
  `p.unsafe_deinit_pointee()` destroys it. `p.unsafe_load()` reads a number.
- `Span(unsafe_ptr=p, length=n)` is a view of $`n` elements from the target
  of `p` on. With $`n = 0` it needs no memory.
- A cast of a pointer leaves its address as it is.
:::

```pins
MojoGrimoire.Interp.pointerRun 14826244909930750746

MojoGrimoire.Interp.pointerCall 6649065926819997441
```
