import VersoManual
import MojoGrimoire.Soundness.ScalarPrintPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The places of print's arguments" =>

:::moduleDocs
:::

Only variables, field reads and element reads contribute delayed places to
the arguments of a print, with their marks. Checking those places again, at any marks,
reads the state alone, and no argument carries literal storage to validate
at load.

:::readable MojoGrimoire.Soundness.ScalarStmtCheck.printLocs MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals MojoGrimoire.Soundness.ScalarStmtCheck.printMoves MojoGrimoire.Soundness.ScalarStmtCheck.printGettersCleanup MojoGrimoire.Soundness.ScalarStmtCheck.printDrops MojoGrimoire.Soundness.ScalarStmtCheck.notWrapped_of_opArg
Each print argument keeps the variables, fields and elements it reads, with a change mark. Checking these places again at any marks reads the state. String literals contribute no place. No argument carries list storage to check at load, literal elements to move, a getter to clean up or a wrapped literal to destroy.
:::

```pins
MojoGrimoire.Soundness.ScalarStmtCheck.printMoves 11998773880312657089

MojoGrimoire.Soundness.ScalarStmtCheck.printGettersCleanup 6616475623685288710

MojoGrimoire.Soundness.ScalarStmtCheck.printLocs 423526200299109335

MojoGrimoire.Soundness.ScalarStmtCheck.printRecheck 12225091464593079901

MojoGrimoire.Soundness.ScalarStmtCheck.printLiterals 1409042317680404389

MojoGrimoire.Soundness.ScalarStmtCheck.printDrops 14454265971314534509

MojoGrimoire.Soundness.ScalarStmtCheck.notWrapped_of_opArg 17717925609049681269
```
