import VersoManual
import MojoGrimoire.Core.SymbolsC
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of the C library, first half: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.firstNamesOfC
*Table: names of the C library.* A program can find these functions and data of the C library by their
names while it runs. They are those of version 2.44 of glibc for x86-64, up to `fputwc` in the order of
their bytes. A name that the library keeps only for old programs is not found, such as `cfree`.
:::

```pins
MojoGrimoire.Core.firstNamesOfC 10901899083028450023
```
