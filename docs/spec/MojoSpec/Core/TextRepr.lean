import VersoManual
import MojoGrimoire.Core.TextRepr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How a text is shown" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.hexByte MojoGrimoire.Core.letterEscape? MojoGrimoire.Core.textRepr MojoGrimoire.Core.textAscii
*Definition: the representation of a text.* It stands in single quotes. A quote
and a backslash follow a backslash, a newline, a tab and a carriage return are
`\n`, `\t` and `\r`, and any other control character of ASCII is `\x` with two
hexadecimal digits. Every other character stands for itself.

*Definition: the text in ASCII.* `ascii(t)` shows every byte that is no printable
ASCII character as an escape, so `é` is `\xc3\xa9`. Its quotes are double ones
when $`t` has a single quote. A quote in $`t` is never escaped, so the result
for a text with both kinds is no literal.
:::

```pins
MojoGrimoire.Core.hexByte 16962508517438823462

MojoGrimoire.Core.letterEscape? 12559200095753060285

MojoGrimoire.Core.textRepr 17322295111548609949

MojoGrimoire.Core.textAscii 17370654172391031903
```
