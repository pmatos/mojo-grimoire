import VersoManual
import MojoGrimoire.Interp.ListMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.ListMethods` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails when
the Lean changes under it.
-/

#doc (Manual) "The methods of a list: readable blocks" =>

:::moduleDocs
:::

The methods of a list that reorder, empty or read its elements, beside
`append` and `pop`. Each runs once its arguments are evaluated, on the
list its receiver locates.

:::readable MojoGrimoire.Interp.elementsEqual
*Definition: equal elements.* Two elements of a list are equal as their
`__eq__` says: two $`\mathsf{Int}`s or two $`\mathsf{Bool}`s when they
hold the same value, and two lists when they have the same length and
equal elements in order.
:::

:::readable MojoGrimoire.Interp.listMethodRun
*Definition: running a list method.* `insert(i, v)` puts $`v` before the
element at index $`i`, or at the end when $`i` is the length; any other
index, a negative one included, stops the program with an index out of
bounds. `clear()` empties the list, then destroys its elements, the first
first. `reverse()` reverses the order of the elements. `__len__()` gives
the number of elements, and `__bool__()` whether there is one.
`count(v)` gives the number of elements equal to $`v`, and
`__contains__(v)` whether there is one, comparing the elements in order
and stopping at the first that is equal. Any other method runs as for
`append` and `pop`.
:::

```pins
MojoGrimoire.Interp.elementsEqual 15923288125784344698

MojoGrimoire.Interp.listMethodRun 16325376459704739236
```
