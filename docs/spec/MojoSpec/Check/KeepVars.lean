import VersoManual
import MojoGrimoire.Check.KeepVars
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Steps that keep the variables" =>

:::moduleDocs (fingerprint := "654968097143709013")
:::

A step of validation keeps the variables when each successful run of it
leaves the list of variable records as it found it. Binds, branches,
loops, recoveries and the combinators that order errors keep any
observation of the state that their parts keep. Running as the check of
an index keeps the variables that the inner step keeps.

:::readable MojoGrimoire.Check.Untouched.SameVars MojoGrimoire.Check.Untouched.SameVars.share0 MojoGrimoire.Check.Untouched.SameVars.share1 MojoGrimoire.Check.Untouched.SameVars.share2 MojoGrimoire.Check.Untouched.Preserves.never MojoGrimoire.Check.Untouched.Preserves.tryCatch MojoGrimoire.Check.Untouched.Preserves.modify MojoGrimoire.Check.Untouched.Preserves.ite (fingerprint := "8500342135579768247")
An action keeps the variables when it keeps the observation of the list
of variable records. A step that is named once and run in several places,
with up to two arguments, keeps them everywhere once it keeps them for
every argument. An action that never succeeds keeps any observation;
a recovery keeps it when the action and its handler do; a change of the
state keeps it when the change does; and a branch keeps it when both of
its arms do.
:::

:::readable MojoGrimoire.Check.Untouched.Preserves.rejectAfter MojoGrimoire.Check.Untouched.Preserves.typedFirst MojoGrimoire.Check.Untouched.Preserves.copyLast MojoGrimoire.Check.Untouched.Preserves.callOrder MojoGrimoire.Check.Untouched.Preserves.rejectMisfit MojoGrimoire.Check.Untouched.Preserves.forM MojoGrimoire.Check.Untouched.Preserves.mapM MojoGrimoire.Check.Untouched.Preserves.restoring MojoGrimoire.Check.Untouched.Preserves.restored (fingerprint := "12013303730098400510")
Rejecting after a step, typing one step before another, rejecting a copy
last, ordering the errors of a call and rejecting a misfit keep an
observation that their steps keep. So does a step for each element of a
list, and a step run from a saved state that is then restored.
:::

:::readable MojoGrimoire.Check.Untouched.SameVars.inIndex MojoGrimoire.Check.Untouched.lift_readonly MojoGrimoire.Check.Untouched.mark_readonly (fingerprint := "13767375743782547920")
Running a step as the check of an index keeps the variables that the step
keeps. Lifting a result and marking the state
read it and change nothing.
:::
