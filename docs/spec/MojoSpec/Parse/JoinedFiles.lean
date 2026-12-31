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
place there. Each file has a name as a module: `pk.sub` for `pk/sub.mojo`, and
for the main file its own name without its directory.
:::

:::readable MojoGrimoire.Parse.Join MojoGrimoire.Parse.inFile MojoGrimoire.Parse.errorItem MojoGrimoire.Parse.importTurn MojoGrimoire.Parse.joinMain
*Rule: what the main file needs.* Every declaration of the main file belongs
to the program. So does each declaration that a `from` import of the main file
names, even when nothing uses it. A `from` import whose name is not found is
an error at its place among the declarations. The value of a constant that is
imported by name, the signature of a function and the traits of a struct are
checked at that place too, before what follows the import. Its body and its
fields come later, with those of its file. In a file with strategies, so do those of the structs
of the main file, after its functions.
:::

:::readable MojoGrimoire.Parse.OtherFiles MojoGrimoire.Parse.joinOthers
*Rule: what the other files give.* A declaration of another file belongs to
the program when a declaration that already does uses it. The others may hold
any error, and it is not reported. The declarations of the main file are
checked first. The others follow in rounds: each round takes the files in the
order in which they were first read, and each file in the order of its text,
until no new declaration is needed.
:::

:::readable MojoGrimoire.Parse.joinFiles MojoGrimoire.Parse.libraryImports MojoGrimoire.Parse.JoinedFiles.errorOf MojoGrimoire.Parse.JoinedFiles.parse
The joined program has the meaning, the errors and the subset of a program of
one file. A syntax error in a declaration of another file is thus reported only
where something needs this declaration.
:::

:::readable MojoGrimoire.Parse.shownTokens?
*Rule: strategies in one file.* A program of one file keeps its own names. Only its calls of the methods that
`std.testing.prop` gives the types of the prelude say which of these they see, by the rule for several files.
The docstring of the file means nothing.
:::

```pins
MojoGrimoire.Parse.shownTokens? 16622613954297905525

MojoGrimoire.Parse.libraryImports 7667787627351406997


MojoGrimoire.Parse.JoinedFiles 3366674614999836683

MojoGrimoire.Parse.freshMark 9248352019354016864

MojoGrimoire.Parse.shiftLines 9165548113630458976

MojoGrimoire.Parse.JoinedFiles.place 11538472314775816910

MojoGrimoire.Parse.Join 11279149795006276905

MojoGrimoire.Parse.inFile 9109552481194828537

MojoGrimoire.Parse.errorItem 9233856485660167060

MojoGrimoire.Parse.joinMain 17251224631585014639

MojoGrimoire.Parse.OtherFiles 4851218308505766848

MojoGrimoire.Parse.joinOthers 18187005065830956609

MojoGrimoire.Parse.joinFiles 8882680175067585414

MojoGrimoire.Parse.JoinedFiles.errorOf 2644771169377808811

MojoGrimoire.Parse.JoinedFiles.parse 6003705859394602896

MojoGrimoire.Parse.importTurn 16744580148340136044
```
