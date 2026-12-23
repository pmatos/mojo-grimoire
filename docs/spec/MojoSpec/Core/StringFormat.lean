import VersoManual
import MojoGrimoire.Core.StringFormat
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String templates" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.FormatPiece MojoGrimoire.Core.FormatState
*Pieces of a template.* `format` reads its template, the text of its
receiver, as text to copy and replacement fields in braces, `{…}`. Each
field names one of the arguments, which it writes as `print` writes it,
or as its representation when it ends in `!r`. A doubled brace, `{{` or
`}}`, is a brace of the text. While it reads, the template remembers the
next argument to take in turn, and whether it has named arguments in
turn or by position.
:::

:::readable MojoGrimoire.Core.unclosedField MojoGrimoire.Core.strayClose MojoGrimoire.Core.mixedIndexing MojoGrimoire.Core.formatField
*A field.* Everything after the first `!` of a field is its
conversion: `s`, or none, writes the argument, `r` writes its
representation, and any other conversion is an error, checked before
the field's name. An empty name takes the next argument in turn, and is
an error when no argument is left. Any other name is read as `Int` reads
text: spaces around it and underscores between digits are allowed, so
`{ 1 }` and `{1_0}` name the arguments 1 and 10. A name that is not a
number names a keyword argument, which `format` never has, and a number
past the arguments is an error. One template cannot take arguments both
in turn and by position: `"{}{0}"` and `"{0}{}"` are both errors.

For example, with the arguments `1` and `"b"`, `"{1}{0}"` gives `b1`,
`"{}{}"` gives `1b`, `"{!r}"` gives `Int(1)`, and `"{2}"` is the error
`Index 2 not in *args`.
:::

:::readable MojoGrimoire.Core.formatPieces MojoGrimoire.Core.formatTemplate
*Reading a template.* A template is read from the left, and its first
error is the one reported. A `}` that is not doubled and closes no field
is an error, and so is a `{` that no `}` closes before the next `{`.
Fields and doubled braces are found in that order: `"{{}}"` is the
text `{}`, and `"{{{}}}"` writes the first argument in braces.
:::

```pins
MojoGrimoire.Core.FormatPiece 18286552509357956251

MojoGrimoire.Core.FormatState 16918721779451649037

MojoGrimoire.Core.unclosedField 2300524622525718521

MojoGrimoire.Core.strayClose 6198490283086366790

MojoGrimoire.Core.mixedIndexing 3335482919149039740

MojoGrimoire.Core.formatField 7120682298361715299

MojoGrimoire.Core.formatPieces 17696859776536172687

MojoGrimoire.Core.formatTemplate 15766538413868762508
```
