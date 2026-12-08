import VersoManual
import MojoGrimoire.Soundness.ScalarPrintPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The places of print's arguments" =>

:::moduleDocs (fingerprint := "4808091040204742451")
:::

Only variables and field reads contribute delayed places to the arguments
of a print, with their marks. Checking those places again, at any marks,
reads the state alone, and no argument carries literal storage to validate
at load.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals (fingerprint := "12157398049517463483")
The places kept for the arguments of a print are the variables and fields they read, with a change mark for each; checking them again at any marks reads the state. A print argument holds no literal storage for a delayed check.
:::
