import VersoManual
import MojoGrimoire.Core.Directories
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Removing files, and directories" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.System.removeFile
*Rule: removing a file.* The path must lead to a file, not to a directory. After
that no path leads to it, but what is open on it still reads and writes it.
:::

:::readable MojoGrimoire.Core.withoutSlashes MojoGrimoire.Core.System.makeDirectory
*Rule: making a directory.* The directory around it must be there, and nothing
may have its name. A `/` at the end of the path changes nothing.
:::

:::readable MojoGrimoire.Core.System.namesIn MojoGrimoire.Core.System.removeDirectory
*Rule: removing a directory.* It must be empty. A path that ends in `.` or `..`
names none that can be removed.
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

MojoGrimoire.Core.System.removeFile 12888998281811255905

MojoGrimoire.Core.withoutSlashes 4740282261482376711

MojoGrimoire.Core.System.makeDirectory 3567337617626273352

MojoGrimoire.Core.System.namesIn 14575545142787657228

MojoGrimoire.Core.System.removeDirectory 14358914277120936711

MojoGrimoire.Core.System.listDirectory 10156827375813856959

MojoGrimoire.Core.System.fileSize 8088845738626033911
```
