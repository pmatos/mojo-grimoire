import VersoManual
import MojoGrimoire.Check.ElaborationReadableRoot
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Readable owned variables" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.RootCleanup.read_root_verdict
On a reachable flow path, a directly named non-alias variable can be read exactly when it has no uninitialized, moved-out or separately constructed part. A successful read yields its declared type and keeps the entire state.
:::

:::readable MojoGrimoire.Check.RootCleanup.readable MojoGrimoire.Check.RootCleanup.no_ancestor MojoGrimoire.Check.RootCleanup.filter_none MojoGrimoire.Check.RootCleanup.clear_all
A whole variable has no enclosing part. Marking the whole value as gone clears every held part, including parts recorded individually after field writes.
:::

:::readable MojoGrimoire.Check.RootCleanup.drop_readable MojoGrimoire.Check.RootCleanup.whole_read_iff
A whole owned value is readable exactly when it has no uninitialized, moved-out or separately constructed part. The record of held and touched fields may otherwise vary. Strict destruction of this value leaves the variable empty with a single whole-value move.
:::

:::readable MojoGrimoire.Check.RootCleanup.lookup_visible MojoGrimoire.Check.RootCleanup.probe_typed MojoGrimoire.Check.RootCleanup.probe_variable MojoGrimoire.Check.RootCleanup.copy_verdict
Once a place is well typed, only `None` fails the test for the missing copy method. An explicit copy of an owned variable resolves its visible declaration. A reachable flow path must supply a readable whole value of a copyable type. The successful result has that variable’s declared type and preserves all bindings.
:::

:::readable MojoGrimoire.Check.RootCleanup.copy_readable
On a reachable flow path, a successful explicit copy of an owned variable leaves the state unchanged. Its success establishes that the entire value is readable.
:::

```pins
MojoGrimoire.Check.RootCleanup.read_root_verdict 6014954231422703253

MojoGrimoire.Check.RootCleanup.readable 14265845606206846488

MojoGrimoire.Check.RootCleanup.no_ancestor 5700697061391487313

MojoGrimoire.Check.RootCleanup.filter_none 2151844370212917330

MojoGrimoire.Check.RootCleanup.clear_all 13071125685703230658

MojoGrimoire.Check.RootCleanup.drop_readable 12756391269683585061

MojoGrimoire.Check.RootCleanup.whole_read_iff 7985683678743290891

MojoGrimoire.Check.RootCleanup.lookup_visible 2823801610395193702

MojoGrimoire.Check.RootCleanup.probe_typed 4626847295015335423

MojoGrimoire.Check.RootCleanup.probe_variable 4981766713969947803

MojoGrimoire.Check.RootCleanup.copy_verdict 14676904585163670449

MojoGrimoire.Check.RootCleanup.copy_readable 11219944852880830968
```
