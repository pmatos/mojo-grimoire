import VersoManual
import MojoGrimoire.Parse.TemplateParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a t-string writes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.WrittenPart MojoGrimoire.Parse.TyEnv.templateArg MojoGrimoire.Parse.TyEnv.templateParts
*Definition: the parts of a t-string.* They are its texts and holes in order,
without the empty texts. A hole with a t-string gives the parts of that one. A hole
borrows the place that it names, also when it is written `x^`, which transfers nothing.
:::

:::readable MojoGrimoire.Parse.TyEnv.writtenArgs MojoGrimoire.Parse.TyEnv.writtenText MojoGrimoire.Parse.TyEnv.templateWriter MojoGrimoire.Parse.TyEnv.writerArgs MojoGrimoire.Parse.TyEnv.writerCall
*Rule: writing a t-string.* `print`, `String`, `Error`, `raise` and the method `write`
write the parts of a t-string one after the other, where another argument writes its
value. Each hole is read when it is written, after all the arguments are
evaluated: `print(t"{n} {f(n)}")` shows what `f` made of $`n`. `format` puts the
text of the t-string in the place of its braces. A `String` that is given one t-string and
nothing else does not count its parts first, although they may be several. `repr` of a t-string is `TString()`.
`raise t"…"` raises an `Error` with the text.
:::

:::readable MojoGrimoire.Parse.TyEnv.templateValue MojoGrimoire.Parse.templateElements
*Rule: any other use.* A t-string elsewhere is a value that shows the text of its
parts, and each one in a list has a type of its own.
:::

```pins
MojoGrimoire.Parse.WrittenPart 5974083995473178697

MojoGrimoire.Parse.TyEnv.templateArg 17635622165811445696

MojoGrimoire.Parse.TyEnv.templateParts 15209843759410206862

MojoGrimoire.Parse.TyEnv.writtenArgs 15343400591862986208

MojoGrimoire.Parse.TyEnv.writtenText 7484842761394079160

MojoGrimoire.Parse.TyEnv.templateWriter 14848165359368181907

MojoGrimoire.Parse.TyEnv.writerArgs 10004668633687965223

MojoGrimoire.Parse.TyEnv.templateValue 14025335692038862729

MojoGrimoire.Parse.templateElements 9970337773284278420

MojoGrimoire.Parse.TyEnv.writerCall 15418655582287703022
```
