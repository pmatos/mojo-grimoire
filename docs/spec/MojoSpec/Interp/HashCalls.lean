import VersoManual
import MojoGrimoire.Interp.HashCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The hash operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.wordOf MojoGrimoire.Interp.ofWord MojoGrimoire.Interp.settledInt MojoGrimoire.Interp.hashResult MojoGrimoire.Interp.hashInto
*Definition: the value of a hash operation.* A hasher holds the word
of `MojoGrimoire.Core.Hasher`, as the `Int` with the same bits. Taking a number, a
`Bool` or a string into it changes that word as defined there. An integer
literal is taken as the `Int` that it becomes.
:::

```pins

MojoGrimoire.Interp.wordOf 18070315694762471582

MojoGrimoire.Interp.ofWord 8601863047848319106

MojoGrimoire.Interp.settledInt 4055702213023814263

MojoGrimoire.Interp.hashResult 11901761212955500297

MojoGrimoire.Interp.hashInto 12705787358223179592
```
