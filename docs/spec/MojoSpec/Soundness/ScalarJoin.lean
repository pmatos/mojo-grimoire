import VersoManual
import MojoGrimoire.Soundness.ScalarJoin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initialization after scalar control-flow joins" =>

:::moduleDocs (fingerprint := "16094480278325124313")
:::

:::readable MojoGrimoire.Soundness.initialized_root MojoGrimoire.Soundness.uninitialize_has_part MojoGrimoire.Soundness.initialized_join_root (fingerprint := "4365386054154767859")
A scalar root is definitely initialized exactly when its list of uninitialized parts is empty. Joining the lists from two paths gives an initialized root exactly when both paths did. The same calculation applies to a possibly held part.
:::

:::readable MojoGrimoire.Soundness.scalarLayout MojoGrimoire.Soundness.ScalarWeaker.layout MojoGrimoire.Soundness.scalarJoin_pair MojoGrimoire.Soundness.scalarJoin_branches (fingerprint := "9554833387176130599")
Aligned variables preserve their name, type and access when the checker joins two branches. Either concrete path satisfies the joined initialization information.
:::

:::readable MojoGrimoire.Soundness.scalarMay_before MojoGrimoire.Soundness.scalarMay_after (fingerprint := "12024768612150259697")
A loop head keeps the incoming definite-initialization requirements and joins the slots that may hold a value. The body exit satisfies this head if it preserves each previously initialized scalar.
:::
