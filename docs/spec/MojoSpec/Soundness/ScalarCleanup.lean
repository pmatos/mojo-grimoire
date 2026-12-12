import VersoManual
import MojoGrimoire.Soundness.ScalarCleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function-exit cleanup of scalar locals" =>

:::moduleDocs
:::

Leaving a scalar function clears the roots of the variables it owns, its locals and its `var` parameters, and skips its `read` and `mut` parameters, whose cells keep their values, and its references bound with `ref`, which it does not own.

:::readable MojoGrimoire.Soundness.CleanupBindings MojoGrimoire.Soundness.Owners MojoGrimoire.Soundness.ScalarFrame.entry MojoGrimoire.Soundness.ScalarFrame.cleanupBindings MojoGrimoire.Soundness.ScalarFrame.rootOrRead MojoGrimoire.Soundness.ScalarFrame.owners MojoGrimoire.Soundness.CleanupBindings.borrowed MojoGrimoire.Soundness.CleanupBindings.clear
At function exit, a reference bound with `ref` is borrowed. Each other binding names a part of a cell. An owned binding names the root and holds a blank or a complete local value, either a scalar or a list of scalars. A borrowed binding names a part that holds a complete value of its type, a scalar, a list of scalars or a struct.

A scalar frame satisfies these conditions. Its bindings other than references are at the root or belong to `read` parameters. Two such bindings in one cell agree on ownership because they are identical or both belong to `read` parameters. Clearing an owned root preserves the conditions for every binding.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.blank MojoGrimoire.Soundness.cleanupRoot
Cleanup skips a reference and a blank cell. For a complete value of a local it clears the cell before destroying the old value, which changes nothing. No cell outside those of the variables changes. The blank representation of either scalar type is the uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.cleanupEach MojoGrimoire.Soundness.destroyOwnedBindings MojoGrimoire.Soundness.destroyOwnedScalar
Cleanup visits entries in the order supplied. At scope exit, it visits the owned variables in reverse environment order. At any fuel and stack depth, destruction from bindings satisfying the conditions above either stops early due to fuel exhaustion, stack exhaustion or an out-of-bounds index, or finishes. On success it changes only the cells of the locals and preserves those conditions.
:::

```pins
MojoGrimoire.Soundness.CleanupBindings 13280107789988842146

MojoGrimoire.Soundness.Owners 10441332046240608743

MojoGrimoire.Soundness.ScalarFrame.cleanupBindings 4871762450767356887

MojoGrimoire.Soundness.ScalarFrame.rootOrRead 8109092977645809704

MojoGrimoire.Soundness.ScalarFrame.owners 6695117342352559817

MojoGrimoire.Soundness.CleanupBindings.borrowed 2023836911717318112

MojoGrimoire.Soundness.CleanupBindings.clear 17186096736573700042

MojoGrimoire.Soundness.ScalarValue.blank 3433959757534165093

MojoGrimoire.Soundness.cleanupRoot 1267294336888952847

MojoGrimoire.Soundness.cleanupEach 17353271724571898510

MojoGrimoire.Soundness.destroyOwnedBindings 8584132285692574967

MojoGrimoire.Soundness.destroyOwnedScalar 9241170815605803442

MojoGrimoire.Soundness.ScalarFrame.entry 1677670364947772316
```
