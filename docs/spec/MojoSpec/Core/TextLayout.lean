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

:::readable MojoGrimoire.Core.TextLayout MojoGrimoire.Core.layoutPrefix MojoGrimoire.Core.TextLayout.mark MojoGrimoire.Core.isLayout MojoGrimoire.Core.splitLayout MojoGrimoire.Core.isBetween MojoGrimoire.Core.placesAfter
*Definition: a layout.* It says which of the arguments of a `print` or a `String`
are `sep` and `end`, since they are evaluated among the values, in the order of the
text. It stands first among them, under a name that no program can write. It also says
which arguments are parts of a t-string that go on the one before, and which are holes.
A value that is no `sep` or `end` stands between two others.
:::

:::readable MojoGrimoire.Core.TextLayout.fileMark MojoGrimoire.Core.writesOnce
*Definition: a text that goes to a file.* Its layout also says that each value
writes its part once. For a `String` a value writes its part twice, since the
first time only counts the bytes.
:::

:::readable MojoGrimoire.Core.TextLayout.outputMark MojoGrimoire.Core.TextLayout.directMark MojoGrimoire.Core.writesDirectly MojoGrimoire.Core.splitOutput
*Definition: a text that goes to an output.* Its layout says that the last
argument names the output, `stdout` or `stderr`. It also says whether the text
goes there by way of a line, as for `print`, or piece by piece, as for `write`.
:::

:::readable MojoGrimoire.Core.TextLayout.order MojoGrimoire.Core.TextLayout.text
*Rule: the text written.* The values are written in order with `sep` between two of
them and `end` after the last. By default `print` separates with a space and ends
the line, and `String` does neither. The parts of a t-string have nothing between them.
:::

:::readable MojoGrimoire.Core.TextLayout.single MojoGrimoire.Core.isHole
*Rule: a t-string alone.* `String` writes its arguments twice, first to find the length
of the text. A t-string that is its only argument is written once.
:::

```pins
MojoGrimoire.Core.TextLayout.text 11924306496358976082

MojoGrimoire.Core.TextLayout.fileMark 11943398694416723649

MojoGrimoire.Core.writesOnce 11572709620060695817

MojoGrimoire.Core.TextLayout.outputMark 9000620011151651517

MojoGrimoire.Core.TextLayout.directMark 1731725632212431574

MojoGrimoire.Core.writesDirectly 9490028184696077539

MojoGrimoire.Core.splitOutput 16785273013712167426

MojoGrimoire.Core.TextLayout.single 11171623326539164188

MojoGrimoire.Core.isHole 13869469021616622705

MojoGrimoire.Core.TextLayout 4204422380656418962

MojoGrimoire.Core.layoutPrefix 2364081229379918010

MojoGrimoire.Core.TextLayout.mark 126534433086593455

MojoGrimoire.Core.isLayout 12468844148260729927

MojoGrimoire.Core.splitLayout 7122455607984600949

MojoGrimoire.Core.isBetween 11333547655433898785

MojoGrimoire.Core.placesAfter 12858505149316703979

MojoGrimoire.Core.TextLayout.order 2995895298584225742
```
