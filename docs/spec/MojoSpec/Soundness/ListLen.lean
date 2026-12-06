import VersoManual
import MojoGrimoire.Soundness.ListLen
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's `len` of a list" =>

:::moduleDocs (fingerprint := "12929013809942431126")
:::

`len` of a list variable locates the variable and reads the list in its cell without its elements, and gives its length. Nothing changes.

:::readable MojoGrimoire.Soundness.readListRoot (fingerprint := "3459433651631637544")
The root of a cell that holds a list can be read without its elements, at every depth, without changing the machine.
:::

:::readable MojoGrimoire.Soundness.lenArg_list (fingerprint := "7430859679021792305")
When the store agrees with the frame of the variables, the argument of `len` that is an initialized list variable reads a list at every fuel, and changes nothing.
:::
