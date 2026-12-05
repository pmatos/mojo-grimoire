import VersoManual
import MojoGrimoire.Soundness.ScalarBind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binding the parameters of a call" =>

:::moduleDocs (fingerprint := "3218382940563890649")
:::

A call binds each parameter of a function whose parameters are `Int` or `Bool` values to its argument. A `read` or a `var` parameter gets a new cell of its own that holds the value passed; a `mut` parameter gets the caller's own cell of the variable passed to it. The cells of the parameters are apart when the call passes distinct variables to its `mut` parameters.

:::readable MojoGrimoire.Soundness.argLocs MojoGrimoire.Soundness.argLocs_map (fingerprint := "6043061656921328841")
The cells that a list of arguments passes by reference are those of its places, in order. Reading evaluated arguments passes by reference the cells that they did.
:::

:::readable MojoGrimoire.Soundness.nodup_map_on MojoGrimoire.Soundness.mem_mutNames (fingerprint := "16656187701540740115")
A list without repeats keeps none under a map that gives distinct values to its distinct elements. A variable passed to a `mut` parameter is an argument of the call, paired with that parameter.
:::

:::readable MojoGrimoire.Soundness.allocRoot MojoGrimoire.Soundness.readRootAny (fingerprint := "1189526700105511152")
Allocating a cell pushes it at the end of the store, and gives the root of that cell. The root of a cell that holds a complete scalar reads as that scalar, with or without the elements of a list, and the read changes nothing.
:::

:::readable MojoGrimoire.Soundness.bindParams_scalar (fingerprint := "11058926091244697280")
Binding the parameters to arguments, one for each, where each argument is a value of its parameter's type or, for a `mut` parameter, the root of the cell of a variable that holds a scalar of its type, and no cell is passed twice, gives each parameter a cell of its own, apart from the others, that holds a scalar of its type. A value gets a new cell past the end of the store it starts from; a `mut` parameter gets the cell passed, a cell of the caller's variables that holds a scalar of the parameter's type, and the function does not own it. Binding only allocates.
:::
