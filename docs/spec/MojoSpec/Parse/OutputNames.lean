import VersoManual
import MojoGrimoire.Parse.OutputNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of the output streams" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.outputCall MojoGrimoire.Parse.bindOutputPlace MojoGrimoire.Parse.bindOutput MojoGrimoire.Parse.bindOutputsIn MojoGrimoire.Parse.bindOutputs
*Rule: the names `stdout`, `stderr` and `stdin`.* An assignment to one of them, or to a
field of one, is an `immutablePlace`. A default value may name one. They are constants, so `stdout^` is a
`transferFromConstant`, and calling one is a `missingMethod`. A variable of the program
with one of these names hides it from its declaration to the end of the block.
:::

```pins
MojoGrimoire.Parse.bindOutput 9199044312229940862

MojoGrimoire.Parse.bindOutputsIn 12660495586144671664

MojoGrimoire.Parse.bindOutputs 14399439672232089283

MojoGrimoire.Parse.outputCall 16437092909003425297

MojoGrimoire.Parse.bindOutputPlace 11932688526885134710
```
