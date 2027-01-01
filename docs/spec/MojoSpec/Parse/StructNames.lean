import VersoManual
import MojoGrimoire.Parse.StructNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names that a struct declares" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.StructNames MojoGrimoire.Parse.structNamesOf MojoGrimoire.Parse.lockNames?
*Definition: the names of a struct.* A struct declares its parameters, its fields, its methods and its constants.
So does a lock of the library: `BlockingSpinLock` has the field `counter`, and an extension cannot add another
member with that name.
:::

```pins

MojoGrimoire.Parse.StructNames 12027370758655317929

MojoGrimoire.Parse.structNamesOf 3786902415403313429

MojoGrimoire.Parse.lockNames? 18384070563710553306

```
