import VersoManual
import MojoGrimoire.Parse.JoinedMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The main file of a program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.errorItem MojoGrimoire.Parse.importTurn MojoGrimoire.Parse.readStruct MojoGrimoire.Parse.withLaterMembers MojoGrimoire.Parse.memberUses MojoGrimoire.Parse.readNeeded MojoGrimoire.Parse.joinMain
*Rule: what the main file needs.* Every declaration of the main file belongs
to the program. So does each declaration that a `from` import of the main file
names, even when nothing uses it. A `from` import whose name is not found is
an error at its place among the declarations. The value of a constant that is
imported by name, the signature of a function and the traits of a struct are
checked at that place too, before what follows the import. Its body and its
fields come later, with those of its file. The heads of the extensions of the main
file stand at the place of the first one. The members of its structs and extensions are read after
all its other declarations, so they see what the imports of the whole file show. A constant
that a declaration above it uses is read at that use, and sees what the imports above show. In a file with
strategies, the structs are read after the other declarations too.
:::

```pins
MojoGrimoire.Parse.joinMain 17347382238534228376

MojoGrimoire.Parse.readNeeded 1675379948336861858

MojoGrimoire.Parse.memberUses 16716860878148615719

MojoGrimoire.Parse.withLaterMembers 2666853039787535041

MojoGrimoire.Parse.readStruct 1394083921767388077

MojoGrimoire.Parse.importTurn 13081806723243728108

MojoGrimoire.Parse.errorItem 9233856485660167060

```
