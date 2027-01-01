import VersoManual
import MojoGrimoire.Comptime.OpenGetters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Subscripts and attributes with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.OpenPart MojoGrimoire.Comptime.OpenPart.method MojoGrimoire.Comptime.openPart?
*Definition: parts of a value.* `q[i]` is a part of $`q`, which `__getitem__` reads and
`__setitem__` writes. `q.x` is one when the struct has no member $`x`, and `__getattr__`
reads it and `__setattr__` writes it, with the name as a text. When a declaration of
the method has parameters in brackets, or one of several has a `where` that is false, the arguments tell which declaration
is meant, if any.
:::

```pins

MojoGrimoire.Comptime.OpenPart 14745115655288561082

MojoGrimoire.Comptime.OpenPart.method 1528407224951680703

MojoGrimoire.Comptime.openPart? 11928167369857951514
```
