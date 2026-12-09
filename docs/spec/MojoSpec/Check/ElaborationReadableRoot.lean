import VersoManual
import MojoGrimoire.Check.ElaborationReadableRoot
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Readable owned variables" =>

:::moduleDocs (fingerprint := "11198341307107778280")
:::

:::readable MojoGrimoire.Check.RootCleanup.read_root_verdict (fingerprint := "6014954231422703253")
On a reachable flow path, a directly named non-alias variable can be read exactly when it has no uninitialized, moved-out or separately constructed part. A successful read yields its declared type and keeps the entire state.
:::

:::readable MojoGrimoire.Check.RootCleanup.readable MojoGrimoire.Check.RootCleanup.no_ancestor MojoGrimoire.Check.RootCleanup.filter_none MojoGrimoire.Check.RootCleanup.clear_all (fingerprint := "5893326673485190038")
A whole variable has no enclosing part. Marking the whole value as gone clears every held part, including parts recorded individually after field writes.
:::

:::readable MojoGrimoire.Check.RootCleanup.drop_readable MojoGrimoire.Check.RootCleanup.whole_read_iff (fingerprint := "8951833841647199411")
A whole owned value is readable exactly when it has no uninitialized, moved-out or separately constructed part. The record of held and touched fields may otherwise vary. Strict destruction of this value leaves the variable empty with a single whole-value move.
:::

:::readable MojoGrimoire.Check.RootCleanup.lookup_visible MojoGrimoire.Check.RootCleanup.probe_variable MojoGrimoire.Check.RootCleanup.copy_verdict (fingerprint := "10445156201355868540")
An explicit copy of an owned variable resolves its visible declaration. A variable of type None has no copy operation. A reachable flow path must supply a readable whole value of a copyable type. The successful result has that variable’s declared type and preserves all bindings.
:::

:::readable MojoGrimoire.Check.RootCleanup.copy_readable (fingerprint := "11219944852880830968")
On a reachable flow path, a successful explicit copy of an owned variable leaves the state unchanged. Its success establishes that the entire value is readable.
:::
