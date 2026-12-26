import VersoManual
import MojoGrimoire.Comptime.Arms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The branch of a comptime if: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.truth MojoGrimoire.Comptime.Arm MojoGrimoire.Comptime.armsOf MojoGrimoire.Comptime.chooseArm
*Rule: `comptime if`.* The branch whose condition holds is the one that runs,
and the others leave no code. Errors that only values tell are not errors of a
branch that is not chosen. A condition that is no `Bool` holds when `Bool(c)` is
`True`, so a text, a list or an optional value may stand there, and so may a value of
a struct with `__bool__`.
:::

```pins
MojoGrimoire.Comptime.truth 7639484045762745347

MojoGrimoire.Comptime.Arm 6307352101634534089

MojoGrimoire.Comptime.armsOf 12495596135554359949

MojoGrimoire.Comptime.chooseArm 5823231087280549358
```
