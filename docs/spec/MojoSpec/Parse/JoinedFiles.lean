import VersoManual
import MojoGrimoire.Parse.JoinedFiles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A program of several files" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.JoinedFiles MojoGrimoire.Parse.freshMark MojoGrimoire.Parse.shiftLines MojoGrimoire.Parse.JoinedFiles.place
*Definition: the joined program.* A program of several files means what one
file means that holds every declaration it needs, each under a name of its own
(`joinedName`). The mark in those names has more underscores when a file
already writes such a name (`freshMark`). Each line keeps its file and its
place there.
:::

:::readable MojoGrimoire.Parse.Join MojoGrimoire.Parse.inFile MojoGrimoire.Parse.errorItem MojoGrimoire.Parse.importTurn MojoGrimoire.Parse.joinMain
*Rule: what the main file needs.* Every declaration of the main file belongs
to the program. So does each declaration that a `from` import of the main file
names, even when nothing uses it. A `from` import whose name is not found is
an error at its place among the declarations. The value of a constant that is
imported by name, the signature of a function and the traits of a struct are
checked at that place too, before what follows the import. Its body and its
fields come later, with those of its file.
:::

:::readable MojoGrimoire.Parse.OtherFiles MojoGrimoire.Parse.joinOthers
*Rule: what the other files give.* A declaration of another file belongs to
the program when a declaration that already does uses it. The others may hold
any error, and it is not reported. The declarations of the main file are
checked first. The others follow in rounds: each round takes the files in the
order in which they were first read, and each file in the order of its text,
until no new declaration is needed.
:::

:::readable MojoGrimoire.Parse.joinFiles MojoGrimoire.Parse.JoinedFiles.errorOf MojoGrimoire.Parse.JoinedFiles.parse
The joined program has the meaning, the errors and the subset of a program of
one file.
:::

```pins

MojoGrimoire.Parse.JoinedFiles 10079216781306061604

MojoGrimoire.Parse.freshMark 3842316508688214159

MojoGrimoire.Parse.shiftLines 6085600536916283401

MojoGrimoire.Parse.JoinedFiles.place 7868862367811888197

MojoGrimoire.Parse.Join 8005061059615751863

MojoGrimoire.Parse.inFile 9826109273696018777

MojoGrimoire.Parse.errorItem 5105117736279210786

MojoGrimoire.Parse.joinMain 1787725243833637861

MojoGrimoire.Parse.OtherFiles 4851218308505766848

MojoGrimoire.Parse.joinOthers 16219358877659493425

MojoGrimoire.Parse.joinFiles 17348329259078453346

MojoGrimoire.Parse.JoinedFiles.errorOf 13619394548009555998

MojoGrimoire.Parse.JoinedFiles.parse 17217382762006028139

MojoGrimoire.Parse.importTurn 10001877063544003104
```
