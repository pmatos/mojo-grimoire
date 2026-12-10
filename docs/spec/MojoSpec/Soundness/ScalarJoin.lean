import VersoManual
import MojoGrimoire.Soundness.ScalarJoin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initialization after scalar control-flow joins" =>

:::moduleDocs
:::

Initialization facts after a conditional must describe either branch. At a loop head the same requirement applies to entry and to the preceding iteration.

:::readable MojoGrimoire.Soundness.initialized_join_root
Where two paths join, a scalar root is definitely initialized exactly when both paths left it initialized. The same calculation applies to a possibly held part.
:::

:::readable MojoGrimoire.Soundness.scalarLayout MojoGrimoire.Soundness.layout_names MojoGrimoire.Soundness.scalarJoin_pair MojoGrimoire.Soundness.scalarJoin_branches
The layout of a variable is its name, type and access mode; lists of variables of the same layout have the same names. Joining matching branch variables preserves their layout. The initialization facts of the joined variables hold whichever path was taken.
:::

:::readable MojoGrimoire.Soundness.scalarMay_before MojoGrimoire.Soundness.scalarMay_after
A loop head keeps the incoming definite-initialization requirements and joins the slots that may hold a value. The body exit satisfies this head if it preserves each previously initialized scalar.
:::

```pins
MojoGrimoire.Soundness.initialized_join_root 16787897712083769193

MojoGrimoire.Soundness.scalarLayout 8903763209610794441

MojoGrimoire.Soundness.layout_names 8177096321835641764

MojoGrimoire.Soundness.scalarJoin_pair 16557253462505640965

MojoGrimoire.Soundness.scalarJoin_branches 1948465293859361209

MojoGrimoire.Soundness.scalarMay_before 13878712146413480738

MojoGrimoire.Soundness.scalarMay_after 17239094833979292264
```
