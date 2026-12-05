import VersoManual
import MojoGrimoire.Soundness.ScalarScopeCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar scope exits" =>

:::moduleDocs (fingerprint := "11109644643325129112")
:::

A scalar scope exit removes exactly the declarations belonging to that scope.

:::readable MojoGrimoire.Soundness.endReads MojoGrimoire.Soundness.endsRead (fingerprint := "4285734209086687544")
Checking whether one local or a list of locals may end can reject. A successful check leaves the state unchanged.
:::

:::readable MojoGrimoire.Soundness.checkedScopeExit (fingerprint := "5322726849876860967")
Leaving a scope removes the prefix of variables introduced since entry. It preserves the order of outer variables, reachability, the current phase of validation and whether every check runs everywhere.
:::
