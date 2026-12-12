import VersoManual
import MojoGrimoire.Check.SameOk
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Agreement on accepted programs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SameOk MojoGrimoire.Check.SameOk.refl MojoGrimoire.Check.SameOk.symm MojoGrimoire.Check.SameOk.trans MojoGrimoire.Check.SameOk.fails MojoGrimoire.Check.SameOk.bind
*Definition: checks that agree.* Two checks agree when each succeeds from
exactly the states the other does, with the same result and state. They
may fail with different errors, but from the same states, and agreement
is kept by sequencing.
:::

:::readable MojoGrimoire.Check.throw_never MojoGrimoire.Check.bind_never MojoGrimoire.Check.tryCatch_agrees
*Fact: handlers that always fail.* A thrown error never succeeds, nor
does a check followed by one that never succeeds. A check whose failure is
handled by a step that never succeeds agrees with the check itself.
:::

```pins
MojoGrimoire.Check.SameOk 2413516531396979584

MojoGrimoire.Check.SameOk.refl 16643600778431454966

MojoGrimoire.Check.SameOk.symm 7673826641365513478

MojoGrimoire.Check.SameOk.trans 5219882998362426899

MojoGrimoire.Check.SameOk.fails 18415077958702443432

MojoGrimoire.Check.SameOk.bind 10311329402987896991

MojoGrimoire.Check.throw_never 7820085652848741861

MojoGrimoire.Check.bind_never 18352636851939162909

MojoGrimoire.Check.tryCatch_agrees 1877805487293540461
```
