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
that a declaration above it uses is read at that use, and sees what the imports above show.
:::

:::readable MojoGrimoire.Parse.OtherFiles MojoGrimoire.Parse.OtherFiles.using MojoGrimoire.Parse.OtherFiles.sees MojoGrimoire.Parse.needsGiven MojoGrimoire.Parse.joinOthers
*Rule: what the other files give.* A declaration of another file belongs to
the program when a declaration that already does uses it. The others may hold
any error, and it is not reported. The declarations of the main file are
checked first. The others follow in rounds: each round takes the files in the
order in which they were first read, and each file in the order of its text,
until no new declaration is needed. An extension of another file belongs to the program when a file or a use of the
program sees it, and so does each of its members that a use finds.
:::

:::readable MojoGrimoire.Parse.joinFiles MojoGrimoire.Parse.JoinedFiles.errorOf MojoGrimoire.Parse.JoinedFiles.parse
The joined program has the meaning, the errors and the subset of a program of
one file. A syntax error in a declaration of another file is thus reported only
where something needs this declaration.
:::

```pins

MojoGrimoire.Parse.JoinedFiles 3366674614999836683

MojoGrimoire.Parse.freshMark 9248352019354016864

MojoGrimoire.Parse.shiftLines 9165548113630458976

MojoGrimoire.Parse.JoinedFiles.place 11538472314775816910

MojoGrimoire.Parse.errorItem 9233856485660167060

MojoGrimoire.Parse.joinMain 7690634192713262045

MojoGrimoire.Parse.OtherFiles 13308929490729052473

MojoGrimoire.Parse.joinOthers 17332880228072289050

MojoGrimoire.Parse.joinFiles 18152719871502958561

MojoGrimoire.Parse.JoinedFiles.errorOf 2644771169377808811

MojoGrimoire.Parse.JoinedFiles.parse 12214114876153305188

MojoGrimoire.Parse.importTurn 13081806723243728108

MojoGrimoire.Parse.readStruct 2613204190597000473

MojoGrimoire.Parse.withLaterMembers 2666853039787535041

MojoGrimoire.Parse.memberUses 16716860878148615719

MojoGrimoire.Parse.readNeeded 1675379948336861858

MojoGrimoire.Parse.OtherFiles.using 14987802528462982150

MojoGrimoire.Parse.OtherFiles.sees 6851322122590559962

MojoGrimoire.Parse.needsGiven 812444262292444121

```
