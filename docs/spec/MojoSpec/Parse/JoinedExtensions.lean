import VersoManual
import MojoGrimoire.Parse.JoinedExtensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A program with its extensions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Join MojoGrimoire.Parse.inFile MojoGrimoire.Parse.JoinedItem
*Definition: a declaration of the program.* A program of several files is made of the
declarations that it needs, of which some are structs and some are heads of extensions.
:::

:::readable MojoGrimoire.Parse.Extended MojoGrimoire.Parse.Extended.using MojoGrimoire.Parse.localSights MojoGrimoire.Parse.withLocalSights MojoGrimoire.Parse.withUsedConstants MojoGrimoire.Parse.joinExtensions
*Rule: the extensions of a program.* The program has every extension of the main file. Of another file it has those
that a file or a function of the program sees. An import in a function shows its extensions in that function only. Of the members of such an extension
only those count that a use finds, that a trait asks for, or that the language itself calls.
:::

```pins

MojoGrimoire.Parse.Join 11279149795006276905

MojoGrimoire.Parse.inFile 9109552481194828537

MojoGrimoire.Parse.JoinedItem 7742574383069354749

MojoGrimoire.Parse.Extended 2296352956121192042

MojoGrimoire.Parse.Extended.using 14771856204027609506

MojoGrimoire.Parse.joinExtensions 17688112832626213139

MojoGrimoire.Parse.localSights 10961739108620109229

MojoGrimoire.Parse.withLocalSights 10702055144330948882

MojoGrimoire.Parse.withUsedConstants 8600176619183361148

```
