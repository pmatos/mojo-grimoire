import VersoManual
import MojoGrimoire.Soundness.ScalarBind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding the parameters of a call" =>

:::moduleDocs
:::

A call binds each scalar passed by value to a fresh cell. Passing a place retains the caller's path. For example, passing `p.left.a` and `p.left.b` to two mutable parameters borrows different fields in the same cell. Passing `p.left` and `p.left.a` would overlap. A read-only struct borrows a temporary or a place in a struct cell of the caller. A read-only list borrows the entire cell of a list variable. Two read-only borrows can share a cell, even at the same path.

:::readable MojoGrimoire.Soundness.argLocs MojoGrimoire.Soundness.argLocs_map MojoGrimoire.Soundness.mem_argLocs
The list of mutable cells records each place passed to a mutable parameter, in argument order. Distinct fields of the same cell give the same cell number. Reading the evaluated arguments preserves this list.
:::

:::readable MojoGrimoire.Soundness.nodup_map_on MojoGrimoire.Soundness.mem_mutNames
A list without repeats keeps none under a map that gives distinct values to its distinct elements. A variable passed to a `mut` parameter is an argument of the call, paired with that parameter.
:::

:::readable MojoGrimoire.Soundness.allocRoot
Allocating a cell pushes it at the end of the store, and gives the root of that cell.
:::

:::readable MojoGrimoire.Soundness.PlacesApart MojoGrimoire.Soundness.PlacesApart.ofRoots MojoGrimoire.Soundness.ArgAt.rootCases
Places passed as arguments may overlap only when both parameters are read-only. In the case where mutable places are restricted to scalar roots, distinct mutable cell numbers suffice. The other places then borrow structs and lists read-only, and neither can occupy the same cell as a scalar at its root.
:::

:::readable MojoGrimoire.Soundness.BoundCell MojoGrimoire.Soundness.BoundCell.roots MojoGrimoire.Soundness.ArgAt.named MojoGrimoire.Soundness.ArgAt.readPlace MojoGrimoire.Soundness.notListParam MojoGrimoire.Soundness.readStructPart MojoGrimoire.Soundness.ScalarValue.ne_struct
A parameter uses a fresh cell for an argument received by value, a temporary, or the reference passed for that parameter. For a temporary, the binding records which parameter receives it and distinguishes an ordinary temporary from one copied back on exit. Every place argument is in an allocated cell named by the caller. Reading its complete value at its path leaves the store unchanged, even if a different field in the same cell is blank. With mutable places restricted to scalar roots this accounts for fresh cells, temporaries, mutable scalar cells and read-only borrows of structs and lists. A signature restricted to scalars and structs excludes the list case.
:::

:::readable MojoGrimoire.Soundness.tempLocs MojoGrimoire.Soundness.bindParams_scalar
The temporaries passed to a call occur in argument order, including the temporary for an element of an `Int` passed `mut`. Suppose each parameter has an argument of its type and none is `out`. Each mutable place must be disjoint from every other place. Temporaries must be distinct and separate from the caller's variables and hence from every place. Binding then gives each parameter a complete value of its type, with overlap allowed only between two read-only parameters. Each temporary remains borrowed at its root. Binding may allocate cells and leaves existing cells unchanged.
:::

```pins
MojoGrimoire.Soundness.notListParam 16436973279672176912

MojoGrimoire.Soundness.argLocs 13234181494209530106

MojoGrimoire.Soundness.argLocs_map 18364452412360270009

MojoGrimoire.Soundness.nodup_map_on 11114934071214296991

MojoGrimoire.Soundness.mem_mutNames 9229047508107605387

MojoGrimoire.Soundness.allocRoot 5544071354971193761

MojoGrimoire.Soundness.BoundCell 7660544039274102902

MojoGrimoire.Soundness.readStructPart 3868853948737565223

MojoGrimoire.Soundness.ScalarValue.ne_struct 13870156460014281544

MojoGrimoire.Soundness.tempLocs 7415811853674612271

MojoGrimoire.Soundness.bindParams_scalar 6663611135362084545

MojoGrimoire.Soundness.mem_argLocs 15400736615723292513

MojoGrimoire.Soundness.PlacesApart 16786046052934214427

MojoGrimoire.Soundness.PlacesApart.ofRoots 12734650626041891079

MojoGrimoire.Soundness.ArgAt.rootCases 10455753028685013353

MojoGrimoire.Soundness.BoundCell.roots 4816952444426367897

MojoGrimoire.Soundness.ArgAt.named 11522421311119339462

MojoGrimoire.Soundness.ArgAt.readPlace 7124500909275288168
```
