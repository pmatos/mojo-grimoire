import VersoManual
import MojoGrimoire.Check.ElaborationCopyBlock
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last use in a sequence of copies" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CopySequence.copies MojoGrimoire.Check.CopySequence.copyStmt MojoGrimoire.Check.CopySequence.lives
A sequence that discards copies may name the same variable many times. Its live roots on entry are precisely the ordinary variables copied in the sequence together with the places still live afterward.
:::

:::readable MojoGrimoire.Check.CopySequence.single MojoGrimoire.Check.CopySequence.same_copy MojoGrimoire.Check.CopySequence.live_kept
A copy statement starts with a fresh operand-change list. When two reachable states agree on a copied owned binding, an accepted copy in either also succeeds in the other, preserving that binding. Releasing another readable owned root preserves reachability.
:::

:::readable MojoGrimoire.Check.CopySequence.checked
For any sequence of discarded copies of ordinary owned variables, successful reachable flow validation implies that its actual last-use releases also validate. The owned-slot order must be distinct. The starting states need agree only on the copied variables. Each whole variable that is live after the sequence keeps its original binding.
:::

```pins
MojoGrimoire.Check.CopySequence.copies 5910899662457780207

MojoGrimoire.Check.CopySequence.copyStmt 6030689260890308733

MojoGrimoire.Check.CopySequence.lives 11453700608063319013

MojoGrimoire.Check.CopySequence.single 10248068219013650007

MojoGrimoire.Check.CopySequence.same_copy 5595996546793088982

MojoGrimoire.Check.CopySequence.live_kept 7747552604023236424

MojoGrimoire.Check.CopySequence.checked 14715139578604117641
```
