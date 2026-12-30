import VersoManual
import MojoGrimoire.Core.FileText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The texts of files and paths" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.openMode?
*Definition: the modes of a file.* `"r"` reads. `"w"` writes, makes the file if
it is missing and empties it if it is there. `"rw"` reads and writes, and makes
a missing file. `"a"` writes at the end, and makes a missing file. Every other
text is no mode. Another program that takes the place of this one does not get the file.
:::

:::readable MojoGrimoire.Core.FileError.reason MojoGrimoire.Core.FileError.text MojoGrimoire.Core.fileInTheWay MojoGrimoire.Core.noMode
*Definition: the texts of errors.* The text of an error names the operation,
the path if the operation has one, the reason in words and its number, as in
`open no.txt: No such file or directory (os error 2)`. A mode that is none, and
a directory that cannot be made because something else has its name, have texts of
their own.
:::

:::readable MojoGrimoire.Core.errorCode MojoGrimoire.Core.errorShown
*Definition: the parts of an error.* `repr` shows an error on a file as `IOError(…)` with
its parts by name: the operation, the path if the text names one, the number if it has
one, the kind and the reason. An error of the library's own has no number there. It counts as
22, an invalid argument, for a mode that is none, and as 84, invalid bytes, otherwise.
:::

:::readable MojoGrimoire.Core.invalidFrom MojoGrimoire.Core.textOf
*Definition: bytes as text.* Bytes are a text when they are valid UTF-8. When
they are not, the error is the index of the first byte that starts no valid
character.
:::

:::readable MojoGrimoire.Core.parentPath? MojoGrimoire.Core.pathName MojoGrimoire.Core.pathHead MojoGrimoire.Core.pathSuffix
*Definition: the parts of a path.* The *name* of a path is what follows its
last `/`, or the whole path. The *suffix* is what follows the last dot of the
name, with the dot. It is empty when that dot starts or ends the name. The
directory of a path is what stands before its last `/`. Its *head* is the same,
but for a name right below the root, whose head is `/`.
:::

:::readable MojoGrimoire.Core.joinPaths
*Definition: joining two paths.* The second path is seen from the first, with one
`/` between them. If it starts at the root, it stands alone.
:::

```pins
MojoGrimoire.Core.openMode? 15269234335466628019

MojoGrimoire.Core.FileError.reason 18351713867063295829

MojoGrimoire.Core.FileError.text 17622639310686433985

MojoGrimoire.Core.fileInTheWay 18408642533975820050

MojoGrimoire.Core.noMode 15147497184094634960

MojoGrimoire.Core.invalidFrom 4045548608516937973

MojoGrimoire.Core.textOf 5185953566330057404

MojoGrimoire.Core.parentPath? 11621349761633770021

MojoGrimoire.Core.pathName 15908477089540028378

MojoGrimoire.Core.pathHead 8489136793080749179

MojoGrimoire.Core.pathSuffix 16378836034744665768

MojoGrimoire.Core.joinPaths 15525128897691462563

MojoGrimoire.Core.errorCode 6594954541921342256

MojoGrimoire.Core.errorShown 1254845054551594676
```
