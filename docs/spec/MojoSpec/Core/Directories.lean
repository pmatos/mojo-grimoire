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
A program that removes a device is outside the subset.
:::

:::readable MojoGrimoire.Core.withoutSlashes MojoGrimoire.Core.directoryRights MojoGrimoire.Core.usualRights MojoGrimoire.Core.System.makeDirectory
*Rule: making a directory.* The directory around it must be there, and nothing
may have its name. A `/` at the end of the path changes nothing. The rights to
it say who may use it. They are only kept, and nothing here is refused for them.
A new directory in the root of the file system is outside the subset.
:::

:::readable MojoGrimoire.Core.System.namesIn MojoGrimoire.Core.System.dropDirectories MojoGrimoire.Core.System.removeDirectory
*Rule: removing a directory.* It must be empty. A path that ends in `.` or `..`
names none that can be removed. What follows when the working directory goes is
outside the subset, and so is the removal of a directory of the root.
:::

:::readable MojoGrimoire.Core.System.listDirectory
*Rule: listing a directory.* The names come in the order of the disk. So a
directory with more than one name in it is outside the subset, and so are the
directories of the root.
:::

:::readable MojoGrimoire.Core.System.fileSize
*Definition: the size of a file.* It is the number of its bytes, and 0 for a device. The size of a
directory depends on the disk, and is outside the subset.
:::

```pins
MojoGrimoire.Core.System.removeFile 17083806327801856323

MojoGrimoire.Core.withoutSlashes 4740282261482376711

MojoGrimoire.Core.System.makeDirectory 7666132724344312146

MojoGrimoire.Core.System.namesIn 9325190696242588058

MojoGrimoire.Core.System.removeDirectory 17261549229740586458

MojoGrimoire.Core.System.listDirectory 17880143518818902995

MojoGrimoire.Core.System.fileSize 6341931539574436352

MojoGrimoire.Core.System.resolveName 14872383812350650588

MojoGrimoire.Core.System.removeName 14733987203393808013

MojoGrimoire.Core.directoryRights 6981679456649130820

MojoGrimoire.Core.usualRights 14924603844674628703

MojoGrimoire.Core.System.dropDirectories 14560695492028593356
```
