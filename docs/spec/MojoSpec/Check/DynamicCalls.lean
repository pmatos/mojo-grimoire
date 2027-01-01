import VersoManual
import MojoGrimoire.Check.DynamicCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the operations on open libraries: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.dynamicSig
*Definition: the hidden functions on libraries.* They open a library by its path and its flags, tell
whether it has a name, give the address of a name, and close it. No program can name them:
`OwnedDLHandle` is written with them.
:::

```pins
MojoGrimoire.Check.dynamicSig 14047411309782288278
```
