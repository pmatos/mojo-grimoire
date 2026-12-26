import VersoManual
import MojoGrimoire.Parse.TemplateParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a t-string writes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.WrittenPart MojoGrimoire.Parse.TyEnv.templateArg MojoGrimoire.Parse.TyEnv.templateParts
*Definition: the parts of a t-string.* They are its texts and holes in order: a text
stands before each hole and after the last one, and it may be empty. A hole with a t-string gives the parts of that one, and a variable that
holds a t-string is one part, which writes itself. A hole
borrows the place that it names, also when it is written `x^`, which transfers nothing.
:::

:::readable MojoGrimoire.Parse.TyEnv.writtenArgs MojoGrimoire.Parse.TyEnv.writtenText MojoGrimoire.Parse.TyEnv.templateWriter MojoGrimoire.Parse.TyEnv.writerArgs MojoGrimoire.Parse.TyEnv.writerCall
*Rule: writing a t-string.* `print`, `String`, `Error`, `raise` and the method `write`
write the parts of a t-string one after the other, where another argument writes its
value. Each hole is read when it is written, after all the arguments are
evaluated: `print(t"{n} {f(n)}")` shows what `f` made of $`n`. `format` puts the
text of the t-string in the place of its braces. A variable that holds a t-string and is the only argument is given as it is, and its value
writes its parts. An empty text is written as well, which shows only in a writer of the program's own: its `write_string` is
called with it. A `String` that is given one t-string and
nothing else does not count its parts first, although they may be several. `repr` of a t-string is `TString()`.
`raise t"…"` raises an `Error` with the text.
:::

:::readable MojoGrimoire.Parse.TyEnv.templateValue
*Rule: any other use.* A t-string elsewhere is a value (`TyEnv.templateMade`), which a variable, a
list, a tuple or an argument holds.
:::

```pins
MojoGrimoire.Parse.WrittenPart 5974083995473178697

MojoGrimoire.Parse.TyEnv.templateArg 16109365162170431684

MojoGrimoire.Parse.TyEnv.templateParts 2750602283995927639

MojoGrimoire.Parse.TyEnv.writtenArgs 15343400591862986208

MojoGrimoire.Parse.TyEnv.writtenText 7484842761394079160

MojoGrimoire.Parse.TyEnv.templateWriter 14848165359368181907

MojoGrimoire.Parse.TyEnv.writerArgs 10084144568264909108

MojoGrimoire.Parse.TyEnv.templateValue 7049707867704092760

MojoGrimoire.Parse.TyEnv.writerCall 15418655582287703022
```
