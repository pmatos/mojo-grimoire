import VersoManual
import MojoGrimoire.Interp.ForeignSort
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions that call back: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.copyElements MojoGrimoire.Interp.sortElements
*Rule: sorting.* `qsort` sorts elements in memory with a function of the program
that compares two of them by their addresses. C does not say which pairs it
compares, nor in which order equal elements end up. The model sorts each half
first and then merges them, so equal elements stay in their order.
:::

:::readable MojoGrimoire.Interp.searchElements
*Rule: searching.* `bsearch` looks for an element in sorted memory. It compares
with the middle one and goes on in one half. It gives the address of an element
for which the function gives 0, or 0.
:::

```pins
MojoGrimoire.Interp.copyElements 7938149315738171071

MojoGrimoire.Interp.sortElements 12141707893694987620

MojoGrimoire.Interp.searchElements 13421661607915450053
```
