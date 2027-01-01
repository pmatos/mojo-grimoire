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

:::readable MojoGrimoire.Parse.OtherFiles MojoGrimoire.Parse.OtherFiles.using MojoGrimoire.Parse.OtherFiles.sees MojoGrimoire.Parse.needsGiven MojoGrimoire.Parse.joinOthers
*Rule: what the other files give.* A declaration of another file belongs to
the program when a declaration that already does uses it. The others may hold
any error, and it is not reported. The declarations of the main file are
checked first. The others follow in rounds until no new declaration is needed. Each round takes the files
read so far, in the order in which they were first read and each in the order of its text, and then the members of structs
that are needed by then, the structs in the order in which something first needed them. A file that is first read during a
round comes after it, with its own functions and then again the members needed by then, before the next such file. An extension of another file belongs to the program when a file or a use of the
program sees it, and so does each of its members that a use finds.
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
MojoGrimoire.Parse.shownTokens? 11117659728579547177

MojoGrimoire.Parse.libraryImports 7667787627351406997

MojoGrimoire.Parse.JoinedFiles 3366674614999836683

MojoGrimoire.Parse.freshMark 9248352019354016864

MojoGrimoire.Parse.shiftLines 9165548113630458976

MojoGrimoire.Parse.JoinedFiles.place 11538472314775816910

MojoGrimoire.Parse.OtherFiles 13308929490729052473

MojoGrimoire.Parse.joinOthers 4358702294551494652

MojoGrimoire.Parse.joinFiles 15384213004609148585

MojoGrimoire.Parse.JoinedFiles.errorOf 2644771169377808811

MojoGrimoire.Parse.JoinedFiles.parse 6003705859394602896

MojoGrimoire.Parse.OtherFiles.using 14987802528462982150

MojoGrimoire.Parse.OtherFiles.sees 6851322122590559962

MojoGrimoire.Parse.needsGiven 812444262292444121

```
