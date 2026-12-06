import VersoManual
import MojoGrimoire.Soundness.ListLenCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating `len` of a list" =>

:::moduleDocs (fingerprint := "12490421531090465757")
:::

Validating the standard library's `len` of a list variable reads the variable by reference, which needs it initialized where ownership is validated, and a list fits `len`: the call is an `Int`, and the validation state is unchanged.

:::readable MojoGrimoire.Soundness.listVarReads (fingerprint := "1812019776767853632")
Reading a variable held as a scalar variable is held, by reference, changes nothing but the changes recorded, and gives its type, and, where ownership is validated, its initialization.
:::

:::readable MojoGrimoire.Soundness.lenListReads (fingerprint := "5451259654597590126")
In a program with no structs and no function named `len`, with no variable named `len` in scope, validating `len` of a list variable changes nothing but the changes recorded, and types the call `Int`.
:::
