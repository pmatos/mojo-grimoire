import VersoManual
import MojoGrimoire.Comptime.OpenGetters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Subscripts and attributes with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.Part MojoGrimoire.Comptime.Part.method MojoGrimoire.Comptime.openPart?
*Definition: parts of a value.* `q[i]` is a part of $`q`, which `__getitem__` reads and
`__setitem__` writes. `q.x` is one when the struct has no member $`x`, and `__getattr__`
reads it and `__setattr__` writes it, with the name as a text. When a declaration of
the method has parameters in brackets, the pass finds the declaration.
:::

```pins

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.Part 2566132651962194556

MojoGrimoire.Comptime.Part.method 16221760743219738740

MojoGrimoire.Comptime.openPart? 18090488786565455689
```
