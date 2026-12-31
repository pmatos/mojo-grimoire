import VersoManual
import MojoGrimoire.Interp.ForeignDescriptors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.ForeignDescriptors` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "C functions on file descriptors: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.surestNumbers MojoGrimoire.Interp.lateNumber MojoGrimoire.Interp.copyDescriptor MojoGrimoire.Interp.copyDescriptorTo
*Rule: `dup` and `dup2`.* `dup(d)` gives a copy of the descriptor `d` with the lowest free number. `dup2(d, n)` makes
`n` the copy, and closes what `n` was before. If `d` is `n`, nothing changes. A copy shares the position, and another program gets it.
How many numbers there are depends on the machine, so a copy with a number from 1024 on is outside the subset.
:::

:::readable MojoGrimoire.Interp.controlDescriptor
*Rule: `fcntl`.* The commands 0 and 1030 copy a descriptor to the lowest free number from the argument on, below 1024 as for `dup2`. With 1030
another program does not get the copy. The command 1 asks whether another program gets the descriptor itself, and 2 says
so. All other commands are outside the subset.
:::

```pins
MojoGrimoire.Interp.copyDescriptor 12039929157958452740

MojoGrimoire.Interp.copyDescriptorTo 2815451517508048730

MojoGrimoire.Interp.controlDescriptor 7508807833916952545

MojoGrimoire.Interp.surestNumbers 15533330142895703110

MojoGrimoire.Interp.lateNumber 15752815233155553994
```
