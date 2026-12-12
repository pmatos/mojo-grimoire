import VersoManual
import MojoGrimoire.Soundness.ScalarBind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding the parameters of a call" =>

:::moduleDocs
:::

A call binds each scalar passed by value to a fresh cell. A mutable scalar uses the caller's variable, possibly through a reference. A read-only struct borrows a temporary or a place in a struct cell of the caller. A read-only list borrows the entire cell of a list variable. Two read-only borrows can share a cell, even at the same path.

:::readable MojoGrimoire.Soundness.argLocs MojoGrimoire.Soundness.argLocs_map
The places passed to mutable parameters give the mutable cells of the call, in argument order. Reading the evaluated arguments preserves this list.
:::

:::readable MojoGrimoire.Soundness.nodup_map_on MojoGrimoire.Soundness.mem_mutNames
A list without repeats keeps none under a map that gives distinct values to its distinct elements. A variable passed to a `mut` parameter is an argument of the call, paired with that parameter.
:::

:::readable MojoGrimoire.Soundness.allocRoot
Allocating a cell pushes it at the end of the store, and gives the root of that cell.
:::

:::readable MojoGrimoire.Soundness.BoundCell MojoGrimoire.Soundness.notListParam MojoGrimoire.Soundness.readStructPart MojoGrimoire.Soundness.ScalarValue.ne_struct
A parameter can have a fresh cell, a mutable scalar cell, a temporary, or a read-only place in a struct or list cell of the caller. A parameter restricted to scalars and structs excludes this last list case. Reading a whole struct at its path changes nothing. A mutable scalar at the root cannot occupy a cell holding a struct or a list.
:::

:::readable MojoGrimoire.Soundness.tempLocs MojoGrimoire.Soundness.bindParams_scalar
The temporaries passed to a call occur in argument order, including the temporary for an element of an `Int` passed `mut`. Suppose each parameter has an argument of its type and none is `out`. Mutable places must be distinct. Temporaries must be distinct and separate from the caller's variables and the mutable places. Binding then gives each parameter a complete value of its type, with overlap allowed only between two read-only parameters. Each temporary remains borrowed at its root. Binding may allocate cells and leaves existing cells unchanged.
:::

```pins
MojoGrimoire.Soundness.notListParam 16436973279672176912

MojoGrimoire.Soundness.argLocs 13234181494209530106

MojoGrimoire.Soundness.argLocs_map 18364452412360270009

MojoGrimoire.Soundness.nodup_map_on 11114934071214296991

MojoGrimoire.Soundness.mem_mutNames 9229047508107605387

MojoGrimoire.Soundness.allocRoot 5544071354971193761

MojoGrimoire.Soundness.BoundCell 253803338394400248

MojoGrimoire.Soundness.readStructPart 3868853948737565223

MojoGrimoire.Soundness.ScalarValue.ne_struct 13870156460014281544

MojoGrimoire.Soundness.tempLocs 7415811853674612271

MojoGrimoire.Soundness.bindParams_scalar 17978360983143857718
```
