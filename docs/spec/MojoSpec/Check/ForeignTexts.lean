import VersoManual
import MojoGrimoire.Check.ForeignTexts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations on texts for C: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.lastingForeignText MojoGrimoire.Check.literalForeign MojoGrimoire.Check.foreignLength MojoGrimoire.Check.foreignString MojoGrimoire.Check.foreignRepr MojoGrimoire.Check.foreignSame MojoGrimoire.Check.foreignSig
*Definition: operations on a text for C.* A program uses a text for C as it uses
other values, with `len`, `==`, `print`, `String` and `repr`. Each use is an operation
of its own, with a name that no program can write. The text for C of a literal may
be used for as long as the program runs.
:::

```pins
MojoGrimoire.Check.lastingForeignText 13517977058297363027

MojoGrimoire.Check.literalForeign 180588970032640891

MojoGrimoire.Check.foreignLength 17552784896187503617

MojoGrimoire.Check.foreignString 12343057096610794003

MojoGrimoire.Check.foreignRepr 9489789748792715193

MojoGrimoire.Check.foreignSame 2988685948880329484

MojoGrimoire.Check.foreignSig 2731220294211466955
```
