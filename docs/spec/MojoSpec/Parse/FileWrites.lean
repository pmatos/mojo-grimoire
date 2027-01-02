import VersoManual
import MojoGrimoire.Parse.FileWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing to a file" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isFileHandle MojoGrimoire.Parse.fileText MojoGrimoire.Parse.unwritten MojoGrimoire.Parse.writeToFile
*Rule: writing values.* `f.write(a, b)` on a file writes the text that
`String(a, b)` gives, but each value writes its part once and not twice.
`p.write_text(a)` makes `String(a)` the text of the file at the path. A value with no text is `notPrintable` in the first, and a
`typeMismatch` in the second. A t-string is written part by part, so each hole counts as a
value of its own.
:::

:::readable MojoGrimoire.Parse.fileMethod?
*Rule: the methods of files and paths that stand for other calls.* These are `write` and
`write_text` of the last rule, and `p.parts()` of a path, also written `Path.parts(p)`. That gives the list of the texts
between the `/` of the path, `p.path.split("/")`: views, which end when the path changes. The
path `/a` has two parts, an empty text and `a`.
:::

:::readable MojoGrimoire.Parse.printToFile MojoGrimoire.Parse.printOutput? MojoGrimoire.Parse.givesFunction
*Rule: printing to a file.* `print(a, b, file=f)` writes to the open file that `f` views the line that
`print(a, b)` prints, by way of the same buffer. `f` is a `BorrowedFileDescriptor`, or a `FileDescriptor` or a
`FileHandle`, which convert to one. Everything else is a `typeMismatch`: a `RawFileDescriptor`, a
`NamedTemporaryFile`, a number, a text, another writer, a function. A value with no text is the error before that.
The arguments are evaluated in the order of the text, `sep`, `end`, `file` and `flush` among them. `flush` takes what
converts to a `Bool`, and anything else is a `typeMismatch`. Every other error of the call comes before one of `file` or `flush`. A write that fails is silent.

`flush=True` changes nothing, as nothing is held back: the file keeps its position and the way in which it is written.
:::

```pins
MojoGrimoire.Parse.isFileHandle 272617964061340744

MojoGrimoire.Parse.fileText 7376040581567955331

MojoGrimoire.Parse.unwritten 526455291963251029

MojoGrimoire.Parse.writeToFile 9827892444622516151

MojoGrimoire.Parse.printToFile 869567420218850163

MojoGrimoire.Parse.fileMethod? 4329048852783944659

MojoGrimoire.Parse.printOutput? 17607849245700980451

MojoGrimoire.Parse.givesFunction 7204647460165495495
```
