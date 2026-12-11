import VersoManual
import MojoGrimoire.Soundness.ScalarBind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding the parameters of a call" =>

:::moduleDocs
:::

A call binds each parameter of a function whose parameters are `Int` or `Bool` values, or `read` structs, to its argument. A `read` or a `var` parameter gets a new cell of its own that holds the value passed; a `mut` parameter gets the caller's own cell of the variable passed to it, or of the variable that a reference passed to it points into. A struct parameter gets the cell of the temporary passed to it. When the cells passed to the `mut` parameters are distinct, the cells of two parameters overlap only when both are `read`, which is what the frame of the body needs.

:::readable MojoGrimoire.Soundness.argLocs MojoGrimoire.Soundness.argLocs_map
The cells that a list of arguments passes by reference are those of its places, in order. Reading evaluated arguments passes by reference the cells that they did.
:::

:::readable MojoGrimoire.Soundness.nodup_map_on MojoGrimoire.Soundness.mem_mutNames
A list without repeats keeps none under a map that gives distinct values to its distinct elements. A variable passed to a `mut` parameter is an argument of the call, paired with that parameter.
:::

:::readable MojoGrimoire.Soundness.allocRoot
Allocating a cell pushes it at the end of the store, and gives the root of that cell.
:::

:::readable MojoGrimoire.Soundness.tempLocs MojoGrimoire.Soundness.bindParams_scalar
The cells of the temporaries that arguments pass are those of the temporaries among them, in order, including the call's temporary for an element of an `Int` passed `mut`. Binding the parameters to arguments, one for each, where each is an argument of its parameter and no cell, of a variable or of a temporary, is passed twice, gives each parameter a cell that holds a whole value of its type, which the cell of another parameter overlaps only when both are `read`. A value gets a new cell past the end of the store it starts from; a `mut` parameter gets the root of the cell passed, a cell of the caller's variables that holds a scalar of the parameter's type; and a struct parameter gets the root of the cell of its temporary. The function owns neither of the last two, and each temporary passed is bound so, at its root. Binding only allocates: it overwrites no cell.
:::

```pins
MojoGrimoire.Soundness.argLocs 2135034039296694078

MojoGrimoire.Soundness.argLocs_map 17735401259256270975

MojoGrimoire.Soundness.nodup_map_on 11114934071214296991

MojoGrimoire.Soundness.mem_mutNames 9229047508107605387

MojoGrimoire.Soundness.allocRoot 5544071354971193761

MojoGrimoire.Soundness.tempLocs 7415811853674612271

MojoGrimoire.Soundness.bindParams_scalar 17881938976558226578
```
