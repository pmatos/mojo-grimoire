import VersoManual
import MojoGrimoire.Interp.Pointer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Pointers" =>

:::moduleDocs
:::

A pointer holds the location of its target. It holds no value of its own, so
the target is read and written where it lies.

:::readable MojoGrimoire.Interp.pointee
*Definition: the target.* `p[]` is the location that the pointer holds.
:::

:::readable MojoGrimoire.Interp.PointerTarget.offset MojoGrimoire.Interp.PointerTarget.distance
*Definition: moving a pointer.* A pointer to the element $`i` of a list or an
array, moved by $`k`, points to the element $`i + k` of the same list. The
distance between two elements of one list is the difference of their
positions. A pointer moved from a value that is no element, and the distance
between values with two owners, have no meaning here.
:::

:::readable MojoGrimoire.Interp.pointerRun MojoGrimoire.Interp.pointerCall
*Rule: the methods.* A call of a method of a pointer evaluates the arguments
and then gives its result. Two pointers are equal when they hold the same
location. Their order is that of the positions of their targets in one list.
:::

```pins
MojoGrimoire.Interp.pointee 15841256883989030933

MojoGrimoire.Interp.PointerTarget.offset 12918780176804316990

MojoGrimoire.Interp.PointerTarget.distance 12043851806508219133

MojoGrimoire.Interp.pointerRun 5011307960571656074

MojoGrimoire.Interp.pointerCall 10280734146822466836
```
