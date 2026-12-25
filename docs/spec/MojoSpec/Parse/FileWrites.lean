import VersoManual
import MojoGrimoire.Parse.FileWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing to a file" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isFileHandle MojoGrimoire.Parse.isLibraryPath MojoGrimoire.Parse.fileArgs MojoGrimoire.Parse.fileText MojoGrimoire.Parse.unwritten MojoGrimoire.Parse.outputType MojoGrimoire.Parse.printToOutput MojoGrimoire.Parse.writeToFile
*Rule: writing values.* `f.write(a, b)` on a file writes the text that
`String(a, b)` gives, but each value writes its part once and not twice.
`p.write_text(a)` makes `String(a)` the text of the file at the path. A value with no text is `notPrintable` in the first, and a
`typeMismatch` in the second. On `stdout` and `stderr` the text of each value
goes out before the next value writes its own, and the values that the call
made die after all of them. A t-string is written part by part, so each hole counts as a
value of its own.
:::

:::readable MojoGrimoire.Parse.fileMethod?
*Rule: the methods of files and paths that stand for other calls.* These are `write` and
`write_text` of the last rule, and `p.parts()` of a path. That gives the list of the texts
between the `/` of the path, `p.path.split("/")`: views, which end when the path changes. The
path `/a` has two parts, an empty text and `a`.
:::

:::readable MojoGrimoire.Parse.printToFile MojoGrimoire.Parse.misfitPrint
*Rule: printing to a file.* `print(a, b, file=f)` writes to the file the text
that `print(a, b)` prints. `sep` and `end` must be literals. A new file, as in
`file=open(p, "w")`, is opened after the values are read, so only variables and
literals can stand before it. On `stdout` and `stderr` the whole text goes out
at once, and the values that the call made die after it. A file of
`NamedTemporaryFile` has `write`, but as a `file` it is a `typeMismatch`, and so is every
value that is no file or output: a number, a text, another writer. An error in the values to print
comes first. Any other use of `file` is outside the subset.
:::

```pins
MojoGrimoire.Parse.isFileHandle 1772194235795793396

MojoGrimoire.Parse.isLibraryPath 2898717270674640010

MojoGrimoire.Parse.fileText 5600657448986599246

MojoGrimoire.Parse.unwritten 526455291963251029

MojoGrimoire.Parse.outputType 17695566120135692947

MojoGrimoire.Parse.printToOutput 9954328300613753524

MojoGrimoire.Parse.writeToFile 7080559950537534490

MojoGrimoire.Parse.printToFile 17932743550438418115

MojoGrimoire.Parse.fileArgs 10071808176544005634

MojoGrimoire.Parse.fileMethod? 7498627158427977227

MojoGrimoire.Parse.misfitPrint 788318314777705676
```
