import VersoManual
import MojoGrimoire.Soundness.ScalarPrintPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The places of print's arguments" =>

:::moduleDocs (fingerprint := "4841096506038102623")
:::

Only variables, field reads and element reads contribute delayed places to
the arguments of a print, with their marks. Checking those places again, at any marks,
reads the state alone, and no argument carries literal storage to validate
at load.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals MojoGrimoire.Soundness.ScalarStmtCheck.printDrops MojoGrimoire.Soundness.ScalarStmtCheck.notWrapped_of_opArg (fingerprint := "6720907741613683063")
The places kept for the arguments of a print are the variables, fields and elements they read, with a change mark for each; checking them again at any marks reads the state. A print argument holds no literal storage for a delayed check, and carries no wrapped literal whose drops die at the load.
:::
