import VersoManual
import MojoGrimoire.Check.ElaborationCopyBlock
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last use in a sequence of copies" =>

:::moduleDocs (fingerprint := "12107875109080159620")
:::

:::readable MojoGrimoire.Check.CopySequence.copies MojoGrimoire.Check.CopySequence.copyStmt MojoGrimoire.Check.CopySequence.mustWrite_copies MojoGrimoire.Check.CopySequence.mem_union_of_left MojoGrimoire.Check.CopySequence.lives (fingerprint := "9642888940213544828")
A sequence that discards copies may name the same variable many times. Its live roots on entry include the ordinary variables copied in the sequence and the places still live afterward, since a slot in the first set of a union is in the union.
:::

:::readable MojoGrimoire.Check.CopySequence.single MojoGrimoire.Check.CopySequence.same_copy MojoGrimoire.Check.CopySequence.live_kept (fingerprint := "17061242874928823581")
A copy statement starts with a fresh operand-change list. When two reachable states agree on a copied owned binding, an accepted copy in either also succeeds in the other, preserving that binding. Releasing another readable owned root preserves reachability.
:::

:::readable MojoGrimoire.Check.CopySequence.checked (fingerprint := "14715139578604117641")
For any sequence of discarded copies of ordinary owned variables, successful reachable flow validation implies that its actual last-use releases also validate. The owned-slot order must be distinct. The starting states need agree only on the copied variables. Each whole variable that is live after the sequence keeps its original binding.
:::
