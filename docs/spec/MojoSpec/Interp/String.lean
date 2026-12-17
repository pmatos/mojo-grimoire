import VersoManual
import MojoGrimoire.Interp.String
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Arg.read MojoGrimoire.Interp.Arg.text
A borrowed argument gives the current contents of its place. A
temporary gives its stored value. A String argument supplies the
text of that value.
:::

:::readable MojoGrimoire.Interp.stringValue (pin := MojoGrimoire.Core.stringUpper) (pin := MojoGrimoire.Core.stringLower) (pin := MojoGrimoire.Core.stringAffixMatches) (pin := MojoGrimoire.Core.intOfString)
A copy has the same text. `upper` and `lower` give the Unicode case
conversions of the text. `byte_length` counts UTF-8 bytes. The empty
String is false and any other String is true. An integer conversion
returns the signed decimal value or raises the corresponding conversion
error.

Addition concatenates the texts in order. An append replaces its
receiver with the concatenation after both operands have been read.
Comparisons use lexicographic order. A prefix or suffix test compares
an affix of the selected byte interval.
:::

:::readable MojoGrimoire.Interp.stringResult
Evaluate the arguments from left to right, then read the borrowed
places. A temporary receiver remains alive through the operation. On
return, release the call's temporaries, including when integer conversion
raises an error.
:::

```pins
MojoGrimoire.Interp.Arg.read 13076083194735050271

MojoGrimoire.Interp.Arg.text 17651921307481749088

MojoGrimoire.Interp.stringValue 8436315765059433175

MojoGrimoire.Core.stringUpper 12708157678191708262

MojoGrimoire.Core.stringLower 1524135086659761234

MojoGrimoire.Core.stringAffixMatches 3069569755890227316

MojoGrimoire.Core.intOfString 12552796595614973222

MojoGrimoire.Interp.stringResult 651675014669443278
```
