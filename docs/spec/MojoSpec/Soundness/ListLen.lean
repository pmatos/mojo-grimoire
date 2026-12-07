import VersoManual
import MojoGrimoire.Soundness.ListLen
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's `len` of a list" =>

:::moduleDocs (fingerprint := "8966611709430505290")
:::

`len` of a list variable locates the variable and reads the list in its cell without its elements, and gives its length. Nothing changes.

:::readable MojoGrimoire.Soundness.readListRoot (fingerprint := "3459433651631637544")
The root of a cell that holds a list can be read without its elements, at every depth, without changing the machine.
:::

:::readable MojoGrimoire.Soundness.lenArg_list (fingerprint := "16891861654539135533")
When the store agrees with the frame of the variables, an initialized list variable has a cell that holds a list, and as the argument of `len` it reads that list at every fuel, without changing the machine.
:::
