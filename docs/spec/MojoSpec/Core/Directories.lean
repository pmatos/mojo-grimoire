import VersoManual
import MojoGrimoire.Core.Directories
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Removing files, and directories" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.System.resolveName MojoGrimoire.Core.System.removeName MojoGrimoire.Core.System.removeFile
*Rule: removing a file.* The path must lead to a file or to a link, not to a
directory. Of a link, the link goes. Of a file, the name goes. When it was the
last, no path leads to the file, but what is open on it still reads and writes it.
:::

:::readable MojoGrimoire.Core.withoutSlashes MojoGrimoire.Core.directoryRights MojoGrimoire.Core.usualRights MojoGrimoire.Core.System.makeDirectory
*Rule: making a directory.* The directory around it must be there, and nothing
may have its name. A `/` at the end of the path changes nothing. The rights to
it say who may use it. They are only kept, and nothing here is refused for them.
:::

:::readable MojoGrimoire.Core.System.namesIn MojoGrimoire.Core.System.dropDirectories MojoGrimoire.Core.System.removeDirectory
*Rule: removing a directory.* It must be empty. A path that ends in `.` or `..`
names none that can be removed. What follows when the working directory goes is
outside the subset.
:::

:::readable MojoGrimoire.Core.System.listDirectory
*Rule: listing a directory.* The names come in the order of the disk. So a
directory with more than one name in it is outside the subset.
:::

:::readable MojoGrimoire.Core.System.fileSize
*Definition: the size of a file.* It is the number of its bytes. The size of a
directory depends on the disk, and is outside the subset.
:::

```pins
MojoGrimoire.Core.System.removeFile 8403058447846331310

MojoGrimoire.Core.withoutSlashes 4740282261482376711

MojoGrimoire.Core.System.makeDirectory 14670114281552377491

MojoGrimoire.Core.System.namesIn 9325190696242588058

MojoGrimoire.Core.System.removeDirectory 4368655208766421716

MojoGrimoire.Core.System.listDirectory 11004263986074650756

MojoGrimoire.Core.System.fileSize 11048977125697462906

MojoGrimoire.Core.System.resolveName 14872383812350650588

MojoGrimoire.Core.System.removeName 14733987203393808013

MojoGrimoire.Core.directoryRights 6981679456649130820

MojoGrimoire.Core.usualRights 14924603844674628703

MojoGrimoire.Core.System.dropDirectories 14560695492028593356
```
