import VersoManual
import MojoGrimoire.Soundness.ListLenCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating `len` of a list" =>

:::moduleDocs (fingerprint := "13711944588018125614")
:::

Validating the standard library's `len` of a list variable reads the variable by reference, which needs it initialized where ownership is validated, and a list fits `len`: the call is an `Int`, and the validation state is unchanged.

:::readable MojoGrimoire.Soundness.lenCallReads (fingerprint := "10723330432045779018")
Validating the standard library's `len` of an argument of the fragment, where validating the argument changes nothing but the changes recorded, changes nothing else, gives an `Int`, and succeeds only when the argument's type fits `len`: an `Int` or a list does, and a `Bool`, `None` and a struct do not.
:::

:::readable MojoGrimoire.Soundness.listVarReads (fingerprint := "1812019776767853632")
Reading a variable held as a scalar variable is held, by reference, changes nothing but the changes recorded, and gives its type, and, where ownership is validated, its initialization.
:::

:::readable MojoGrimoire.Soundness.lenListReads (fingerprint := "1594540043952950880")
In a program that declares neither a struct nor a function named `len`, with no variable named `len` in scope, validating `len` of a list variable changes nothing but the changes recorded, and types the call `Int`.
:::
