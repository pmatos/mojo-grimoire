import VersoManual
import MojoGrimoire.Core.SystemPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places in the file system: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.FilePlace MojoGrimoire.Core.temporaryRoot MojoGrimoire.Core.rootName MojoGrimoire.Core.rootNames MojoGrimoire.Core.devicePlace MojoGrimoire.Core.outermost MojoGrimoire.Core.inRoot
*Definition: places.* A place is the list of names that lead to it from the
directory where the program starts. Two more places are known, each with a first name of
its own. One is the directory for temporary files, `/tmp`. The other is the
root of the file system, `/`.

A program finds in the root only the directories that every such system may have there. What
is in them is not known, but for the devices. So a
path to a name that the root does not have leads nowhere, and a path into one of
its directories is outside the subset. A program can change nothing in the root.
:::

:::readable MojoGrimoire.Core.OpenTarget MojoGrimoire.Core.devices MojoGrimoire.Core.device?
*Definition: what a descriptor stands for.* It is standard input, the output of the program, its standard error
output, a file, a directory, the
device `/dev/null` or one end of a pipe. Two *devices* have names in the directory `/dev`.
They are `/dev/null`, which has no bytes and keeps none, and `/dev/stdin`, which is
standard input.
:::

```pins
MojoGrimoire.Core.FilePlace 12546638905021881111

MojoGrimoire.Core.temporaryRoot 5212276138012812045

MojoGrimoire.Core.rootName 7252328480363056214

MojoGrimoire.Core.rootNames 12737002686863885887

MojoGrimoire.Core.devicePlace 10818609363494222775

MojoGrimoire.Core.outermost 15510094292605810683

MojoGrimoire.Core.inRoot 635386866760415619

MojoGrimoire.Core.OpenTarget 13283852592389171458

MojoGrimoire.Core.devices 12469102229683324479

MojoGrimoire.Core.device? 7866011630107740593
```
