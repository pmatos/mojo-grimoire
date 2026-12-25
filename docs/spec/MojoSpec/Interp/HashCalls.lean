import VersoManual
import MojoGrimoire.Interp.HashCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The hash operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.wordOf MojoGrimoire.Interp.ofWord MojoGrimoire.Interp.settledInt MojoGrimoire.Interp.hashResult MojoGrimoire.Interp.byteArray? MojoGrimoire.Interp.hashInto
*Definition: the value of a hash operation.* A hasher holds the word
of `MojoGrimoire.Core.Hasher`, as the `Int` with the same bits. Taking a number, a
vector, a `Bool`, a string or a view of bytes into it changes that word as defined there. An integer
literal is taken as the `Int` that it becomes.
:::

```pins
MojoGrimoire.Interp.wordOf 9464888961231196080

MojoGrimoire.Interp.ofWord 3583063630237199220

MojoGrimoire.Interp.settledInt 4658861309058321628

MojoGrimoire.Interp.hashResult 112500955705639242

MojoGrimoire.Interp.hashInto 4703685882690415664

MojoGrimoire.Interp.byteArray? 1827836260308998044
```
