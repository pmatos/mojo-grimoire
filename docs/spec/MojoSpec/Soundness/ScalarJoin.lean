import VersoManual
import MojoGrimoire.Soundness.ScalarJoin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initialization after scalar control-flow joins" =>

:::moduleDocs (fingerprint := "8412030623538906474")
:::

Initialization facts after a conditional must describe either branch. At a loop head the same requirement applies to entry and to the preceding iteration.

:::readable MojoGrimoire.Soundness.initialized_join_root (fingerprint := "16787897712083769193")
Where two paths join, a scalar root is definitely initialized exactly when both paths left it initialized. The same calculation applies to a possibly held part.
:::

:::readable MojoGrimoire.Soundness.scalarLayout MojoGrimoire.Soundness.layout_names MojoGrimoire.Soundness.scalarJoin_pair MojoGrimoire.Soundness.scalarJoin_branches (fingerprint := "10135565925326550446")
The layout of a variable is its name, type and access mode; lists of variables of the same layout have the same names. Joining matching branch variables preserves their layout. The initialization facts of the joined variables hold whichever path was taken.
:::

:::readable MojoGrimoire.Soundness.scalarMay_before MojoGrimoire.Soundness.scalarMay_after (fingerprint := "12024768612150259697")
A loop head keeps the incoming definite-initialization requirements and joins the slots that may hold a value. The body exit satisfies this head if it preserves each previously initialized scalar.
:::
