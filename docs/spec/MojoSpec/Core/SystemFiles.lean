import VersoManual
import MojoGrimoire.Core.SystemFiles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Files and errors of the system: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.System.isThere
*Definition: whether a file is there.* A path leads to something when there is a
file, a device or a directory at its end. A path to a file or a device must not end in `/`.
:::

:::readable MojoGrimoire.Core.openModeOf
*Definition: the modes of `fopen`.* `r` reads a file that is there. `w` makes an
empty file, and `a` writes at the end of a file, which it makes when there is
none. With `+` the program may both read and write. The letter `b` changes
nothing. Any other mode is an error.
:::

:::readable MojoGrimoire.Core.errorMessages MojoGrimoire.Core.errorMessage
*Definition: the messages of errors.* Each error of the system has a number and
a message. A number that no error has gets a message that says so.
:::

```pins
MojoGrimoire.Core.System.isThere 794226771739724785

MojoGrimoire.Core.openModeOf 11863850118626065080

MojoGrimoire.Core.errorMessages 14020476374936781669

MojoGrimoire.Core.errorMessage 18259822405164095841
```
