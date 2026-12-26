import VersoManual
import MojoGrimoire.Core.Links
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Links, the working directory and temporary files" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.System.newName MojoGrimoire.Core.System.makeLink MojoGrimoire.Core.System.addName
*Rule: links and further names.* Both need a name that nothing has yet, in a
directory that is there. A link may hold any path but the empty one. Only a file
can have a further name. One for a link is outside the subset, and so is a new name
in the root of the file system.
:::

:::readable MojoGrimoire.Core.FileStatus MojoGrimoire.Core.System.status
*Rule: what is known of a file.* The mode of a file is one number: its kind, and
the rights to it, which are always the usual ones. That of a directory has the
rights that it was made with. A link has the length of its path as its size. The
size of a directory, and how many names it has, depend on the disk and are
outside the subset. The device `/dev/null` has the size 0. All of this is outside the
subset for standard input and for what else is in the root of the file system.
:::

:::readable MojoGrimoire.Core.System.absolute MojoGrimoire.Core.System.realPath MojoGrimoire.Core.System.changeDirectory
*Rule: the working directory.* A program can make another directory the one that
paths lead from. The path from the root to a directory starts with that of the
directory where the program starts, which is part of its surroundings. The real
path of a file has no link in it, and no `.` or `..`.
:::

:::readable MojoGrimoire.Core.System.removeTree
*Rule: removing a directory with what is in it.* All names below it go. A file
that has another name elsewhere stays, and so does what a link leads to. Nothing in
the root of the file system can be removed.
:::

:::readable MojoGrimoire.Core.temporaryCharacters MojoGrimoire.Core.SharedRandom.below MojoGrimoire.Core.SharedRandom.name
*Rule: the names of temporary files.* Each character of such a name is chosen by
one number of the generator that the program shares. So a program that sets its
key knows the names, and each name uses numbers up.
:::

```pins
MojoGrimoire.Core.System.newName 10618135394324069693

MojoGrimoire.Core.System.makeLink 17798540599064795361

MojoGrimoire.Core.System.addName 9874748949007378090

MojoGrimoire.Core.FileStatus 11264123052871706567

MojoGrimoire.Core.System.status 7113284619772361678

MojoGrimoire.Core.System.absolute 9543914333940663051

MojoGrimoire.Core.System.realPath 11111221882665236046

MojoGrimoire.Core.System.changeDirectory 10105357311005281536

MojoGrimoire.Core.System.removeTree 13025112139863948488

MojoGrimoire.Core.temporaryCharacters 8988361535763551604

MojoGrimoire.Core.SharedRandom.below 11480831219313410173

MojoGrimoire.Core.SharedRandom.name 5364081469231287205
```
