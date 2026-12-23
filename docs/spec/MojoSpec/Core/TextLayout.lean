import VersoManual
import MojoGrimoire.Core.TextLayout
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.TextLayout` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Separator and end of written text: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.TextLayout MojoGrimoire.Core.layoutPrefix MojoGrimoire.Core.TextLayout.mark MojoGrimoire.Core.isLayout MojoGrimoire.Core.splitLayout
*Definition: a layout.* It says which of the arguments of a `print` or a `String`
are `sep` and `end`, since they are evaluated among the values, in the order of the
text. It stands first among them, under a name that no program can write.
:::

:::readable MojoGrimoire.Core.TextLayout.fileMark MojoGrimoire.Core.writesOnce
*Definition: a text that goes to a file.* Its layout also says that each value
writes its part once. For a `String` a value writes its part twice, since the
first time only counts the bytes.
:::

:::readable MojoGrimoire.Core.TextLayout.outputMark MojoGrimoire.Core.directMark MojoGrimoire.Core.writesDirectly MojoGrimoire.Core.splitOutput
*Definition: a text that goes to an output.* Its layout says that the last
argument names the output, `stdout` or `stderr`. It also says whether the text
goes there as one, as for `print`, or value by value, as for `write`.
:::

:::readable MojoGrimoire.Core.TextLayout.text
*Rule: the text written.* The values are written in order with `sep` between two of
them and `end` after the last. By default `print` separates with a space and ends
the line, and `String` does neither.
:::

```pins

MojoGrimoire.Core.TextLayout 7431460214135474695

MojoGrimoire.Core.layoutPrefix 2364081229379918010

MojoGrimoire.Core.TextLayout.mark 9531468640658455022

MojoGrimoire.Core.isLayout 12468844148260729927

MojoGrimoire.Core.splitLayout 9359665801491390148

MojoGrimoire.Core.TextLayout.text 14793130381037822868

MojoGrimoire.Core.TextLayout.fileMark 11943398694416723649

MojoGrimoire.Core.writesOnce 11572709620060695817

MojoGrimoire.Core.TextLayout.outputMark 9000620011151651517

MojoGrimoire.Core.directMark 9646888859483036368

MojoGrimoire.Core.writesDirectly 3518334093694409349

MojoGrimoire.Core.splitOutput 16785273013712167426
```
