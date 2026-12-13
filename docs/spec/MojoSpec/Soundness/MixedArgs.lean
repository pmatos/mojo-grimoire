import VersoManual
import MojoGrimoire.Soundness.MixedArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Delayed loads around a nested call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.PendingOrigin MojoGrimoire.Soundness.PreparedField.originOf
A borrow keeps its full path while later arguments run. A scalar place awaiting a by-value load can change before that load. Its copy cannot supply a mutable argument.
:::

:::readable MojoGrimoire.Soundness.evalArgs_mixed
Consider `offset(q.a, q.a, bump(q), q.b)`, where the first and last parameters are mutable and the middle two take integers by value. If `q.a` starts at `1` and `bump` increments it, the second argument loads `2`. Replacing that argument with `q.a + 10` gives `11` because the addition finishes before `bump` runs. Every argument has the expected type in the store left by the last argument.
:::

```pins
MojoGrimoire.Soundness.PendingOrigin 11270956964431168169

MojoGrimoire.Soundness.PreparedField.originOf 4650694499477010597

MojoGrimoire.Soundness.evalArgs_mixed 16008383465197389359
```
