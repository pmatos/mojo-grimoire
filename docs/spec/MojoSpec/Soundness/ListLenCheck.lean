import VersoManual
import MojoGrimoire.Soundness.ListLenCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating `len` of a list" =>

:::moduleDocs
:::

Validating the standard library's `len` of a list variable reads the variable by reference, which needs it initialized where ownership is validated, and a list fits `len`: the call is an `Int`, and the validation state is unchanged.

:::readable MojoGrimoire.Soundness.lenCallReads
Validating the standard library's `len` of an argument of the fragment, where validating the argument changes nothing but the changes recorded, changes nothing else, gives an `Int`, and succeeds only when the argument's type fits `len`: an `Int` or a list does, and a `Bool`, `None` and a struct do not.
:::

:::readable MojoGrimoire.Soundness.listVarReads
Reading a variable held as a scalar variable is held, by reference, changes nothing but the changes recorded, and gives its type, and, where ownership is validated, its initialization.
:::

:::readable MojoGrimoire.Soundness.lenListReads
In a program that declares neither a struct nor a function named `len`, with no variable named `len` in scope, validating `len` of a list variable changes nothing but the changes recorded, and types the call `Int`.
:::

```pins
MojoGrimoire.Soundness.lenCallReads 1660112870687985583

MojoGrimoire.Soundness.listVarReads 1812019776767853632

MojoGrimoire.Soundness.lenListReads 1594540043952950880
```
