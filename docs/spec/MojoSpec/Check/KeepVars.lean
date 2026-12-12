import VersoManual
import MojoGrimoire.Check.KeepVars
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Steps that keep the variables" =>

:::moduleDocs
:::

A step of validation keeps the variables when each successful run of it
preserves both the list of variable records and reachability. Binds, branches,
loops, recoveries and the combinators that order errors keep any
observation of the state that their parts keep.

:::readable MojoGrimoire.Check.Untouched.SameVars MojoGrimoire.Check.Untouched.SameVars.vars MojoGrimoire.Check.Untouched.SameVars.live MojoGrimoire.Check.Untouched.SameVars.share0 MojoGrimoire.Check.Untouched.SameVars.share1 MojoGrimoire.Check.Untouched.SameVars.share2 MojoGrimoire.Check.Untouched.Preserves.never MojoGrimoire.Check.Untouched.Preserves.tryCatch MojoGrimoire.Check.Untouched.Preserves.modify MojoGrimoire.Check.Untouched.Preserves.ite
The records and reachability can each be used separately. A step
that is named once and run in several places,
with up to two arguments, keeps them everywhere once it keeps them for
every argument. An action that never succeeds keeps any observation;
a recovery keeps it when the action and its handler do; a change of the
state keeps it when the change does; and a branch keeps it when both of
its arms do.
:::

:::readable MojoGrimoire.Check.Untouched.Preserves.rejectAfter MojoGrimoire.Check.Untouched.Preserves.typedFirst MojoGrimoire.Check.Untouched.Preserves.copyLast MojoGrimoire.Check.Untouched.Preserves.callOrder MojoGrimoire.Check.Untouched.Preserves.rejectMisfit MojoGrimoire.Check.Untouched.Preserves.forM MojoGrimoire.Check.Untouched.Preserves.mapM MojoGrimoire.Check.Untouched.Preserves.restoring MojoGrimoire.Check.Untouched.Preserves.restored
Rejecting after a step, typing one step before another, rejecting a copy
last, ordering the errors of a call and rejecting a misfit keep an
observation that their steps keep. So does a step for each element of a
list, and a step run from a saved state that is then restored.
:::

:::readable MojoGrimoire.Check.Untouched.Preserves.agrees MojoGrimoire.Check.Untouched.Preserves.deferMatch MojoGrimoire.Check.Untouched.Preserves.deferMatch? MojoGrimoire.Check.Untouched.Preserves.deferList?
A step that succeeds exactly where one that keeps an observation does
keeps it too, and so does a match whose failure waits for what comes
after its argument, a literal argument's included.
:::

:::readable MojoGrimoire.Check.Untouched.lift_readonly MojoGrimoire.Check.Untouched.mark_readonly
Lifting a result and marking the state read it and change nothing.
:::

```pins
MojoGrimoire.Check.Untouched.SameVars 2302493863255725245

MojoGrimoire.Check.Untouched.SameVars.share0 15962014447941019894

MojoGrimoire.Check.Untouched.SameVars.share1 44443375954500828

MojoGrimoire.Check.Untouched.SameVars.share2 5945300246665029027

MojoGrimoire.Check.Untouched.Preserves.never 2814764466143322943

MojoGrimoire.Check.Untouched.Preserves.tryCatch 14211328210124262793

MojoGrimoire.Check.Untouched.Preserves.modify 1407184414947163445

MojoGrimoire.Check.Untouched.Preserves.ite 6192387445496586018

MojoGrimoire.Check.Untouched.Preserves.rejectAfter 3589489405434036243

MojoGrimoire.Check.Untouched.Preserves.typedFirst 10477459185458083385

MojoGrimoire.Check.Untouched.Preserves.copyLast 6666634217216830947

MojoGrimoire.Check.Untouched.Preserves.callOrder 12142857830111405200

MojoGrimoire.Check.Untouched.Preserves.rejectMisfit 17163511339240464965

MojoGrimoire.Check.Untouched.Preserves.forM 969843568118293422

MojoGrimoire.Check.Untouched.Preserves.mapM 11573064423091344201

MojoGrimoire.Check.Untouched.Preserves.restoring 8552773271982118753

MojoGrimoire.Check.Untouched.Preserves.restored 14596008638411829100

MojoGrimoire.Check.Untouched.lift_readonly 13036647184602264562

MojoGrimoire.Check.Untouched.mark_readonly 17385183535491390649

MojoGrimoire.Check.Untouched.Preserves.agrees 2995437317185848380

MojoGrimoire.Check.Untouched.Preserves.deferMatch 12050755756353014239

MojoGrimoire.Check.Untouched.Preserves.deferMatch? 376495418455102478

MojoGrimoire.Check.Untouched.Preserves.deferList? 9712783900374797442

MojoGrimoire.Check.Untouched.SameVars.vars 11748240850469510093

MojoGrimoire.Check.Untouched.SameVars.live 3758595356395989638
```
