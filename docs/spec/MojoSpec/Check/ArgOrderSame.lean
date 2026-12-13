import VersoManual
import MojoGrimoire.Check.ArgOrderSame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checks that agree" =>

:::moduleDocs
:::

Two checks of a program agree when each succeeds exactly where the other
does. They may fail with different errors.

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

:::readable MojoGrimoire.Check.deferMatch_agrees MojoGrimoire.Check.deferMatch?_agrees MojoGrimoire.Check.deferList?_agrees MojoGrimoire.Check.resultCopyLast_handler_fails
*Fact: a match that waits succeeds as the match does.* A match whose
failure waits for what comes after its argument agrees with the match. The
handler that copies a returned reference as part of its match never
succeeds.
:::

:::readable MojoGrimoire.Check.bind_at MojoGrimoire.Check.run_bind_ok MojoGrimoire.Check.requireImplicitCopy_run MojoGrimoire.Check.expectArg_run MojoGrimoire.Check.instCall_keeps MojoGrimoire.Check.copy_commutes MojoGrimoire.Check.after_commutes MojoGrimoire.Check.expect_commutes
*Fact: the copy of a result moves.* The copy of a value commutes with the
misfit of its type, and with the record of an instantiated body, which
keeps whether copies are checked. It commutes
with the steps after a method call too. In either order, the steps succeed from
the same states with the same result and state.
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

MojoGrimoire.Check.deferMatch_agrees 13144087842081167064

MojoGrimoire.Check.deferMatch?_agrees 11330337943239777351

MojoGrimoire.Check.deferList?_agrees 15585322017775542256

MojoGrimoire.Check.resultCopyLast_handler_fails 7054452733322805768

MojoGrimoire.Check.bind_at 18302593546220546886

MojoGrimoire.Check.run_bind_ok 11334655226649097237

MojoGrimoire.Check.requireImplicitCopy_run 13181957313741847202

MojoGrimoire.Check.expectArg_run 16160337687511523911

MojoGrimoire.Check.instCall_keeps 1648758695747546274

MojoGrimoire.Check.copy_commutes 7104401453420514283

MojoGrimoire.Check.after_commutes 9737622598430689710

MojoGrimoire.Check.expect_commutes 10655280040440352080
```
