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

MojoGrimoire.Core.splitLayout 15744420061572837172

MojoGrimoire.Core.TextLayout.text 14793130381037822868
```
