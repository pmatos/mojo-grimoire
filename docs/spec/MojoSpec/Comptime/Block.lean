import VersoManual
import MojoGrimoire.Comptime.Block
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Blocks with compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.computeRest MojoGrimoire.Comptime.blockStep
*Rule: after the end of a path.* What follows a `return` or a `raise` is not
reached. When the `return` stands in the chosen branch of a `comptime if`, the
calls that follow are not reached. But each `comptime assert`, each condition of a
`comptime if`, the range of a `comptime for` and each compile-time value that is
not discarded still is, in the blocks of plain statements too. In
```
def f[b: Bool]():
    comptime if b:
        return
    comptime assert not b
```
the call `f[True]()` is `violatedConstraint`.
:::

```pins
MojoGrimoire.Comptime.computeRest 11322244925838094408

MojoGrimoire.Comptime.blockStep 13917439556973839397
```
