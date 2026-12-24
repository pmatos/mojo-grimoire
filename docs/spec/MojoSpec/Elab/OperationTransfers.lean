import VersoManual
import MojoGrimoire.Elab.OperationTransfers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Elab.OperationTransfers` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "What elaboration transfers: readable blocks" =>

:::moduleDocs
:::

A subscript whose index is a place read releases the slots whose last use
that read is, so the destruction of values must know which slots an index
transfers from. It collects them from those of the operands, as it does the
used and destroyed slots.

:::readable MojoGrimoire.Elab.mem_transferredIn MojoGrimoire.Elab.MovedList MojoGrimoire.Elab.transferredArgs_moved MojoGrimoire.Elab.consumedIn_index MojoGrimoire.Elab.consumedList_index MojoGrimoire.Elab.consumedIndex_index MojoGrimoire.Elab.consumedIn_standing MojoGrimoire.Elab.consumedList_standing MojoGrimoire.Elab.consumedIndex_standing MojoGrimoire.Elab.consumedIn_plain MojoGrimoire.Elab.consumedIn_valueOf
*Lemma: what an input transfers from.* A slot that an expression transfers
from is one that it moves, or that a consuming method moves from, whole or
in part, and a list of operands transfers from the slots that one of them
does. What the `var` arguments of a call transfer, its arguments move. Which
slots consuming methods move from does not depend on which slots the
function owns, nor on whether the expression is in an index, nor on
whether the literals in it are built in their turn.
:::

:::readable MojoGrimoire.Elab.elabExpr_transferred MojoGrimoire.Elab.elabOps_transferred MojoGrimoire.Elab.elabLate_transferred MojoGrimoire.Elab.elabWrapped_transferred MojoGrimoire.Elab.elabPlaceSum_transferred
*Lemma: the destruction of values finds transfers.* A slot is one that making
an expression, a list of operands or a place explicit gives as transferred
from exactly when the input transfers from it. The proof is by mutual
induction on expressions, lists of them and places.
:::

:::readable MojoGrimoire.Elab.contains_iff_of_mem_iff MojoGrimoire.Elab.indexEarlyOf_eq
*Lemma.* A slot is looked up alike in two lists that hold it alike. So the
releases of a bare place index found from what making it
explicit returns are those found by walking it again.
:::

:::readable MojoGrimoire.Elab.elabPlace_var MojoGrimoire.Elab.elabPlace_field MojoGrimoire.Elab.elabPlace_transferred MojoGrimoire.Elab.elabPlace_index
*Theorem: the explicit form of a place.* A variable has no index, and a
field or a transferred place has the indices of the place under it. An
element $`p[e]` keeps live, while the indices of $`p` are made explicit, what
$`e` uses, makes $`e` explicit with the slots live once it is evaluated, and
releases what the last use of which it is, as walking $`p` and $`e` again
would find.
:::

```pins
MojoGrimoire.Elab.contains_iff_of_mem_iff 10446237500562968833

MojoGrimoire.Elab.mem_transferredIn 13108036055825004016

MojoGrimoire.Elab.MovedList 13335642181749206278

MojoGrimoire.Elab.transferredArgs_moved 7875103792727181071

MojoGrimoire.Elab.consumedIn_index 10507839101266541805

MojoGrimoire.Elab.consumedList_index 14928176774058347261

MojoGrimoire.Elab.consumedIndex_index 11115808445153182393

MojoGrimoire.Elab.elabExpr_transferred 11893645054402516043

MojoGrimoire.Elab.elabOps_transferred 10889066052076234349

MojoGrimoire.Elab.elabLate_transferred 4779974356549748751

MojoGrimoire.Elab.elabPlaceSum_transferred 4247639982491985186

MojoGrimoire.Elab.indexEarlyOf_eq 5331851977266942499

MojoGrimoire.Elab.elabPlace_var 11486248668908741782

MojoGrimoire.Elab.elabPlace_field 3265271168372903072

MojoGrimoire.Elab.elabPlace_transferred 13488752305273143072

MojoGrimoire.Elab.elabPlace_index 10085150532782792034

MojoGrimoire.Elab.consumedIn_standing 16495972914012156796

MojoGrimoire.Elab.consumedList_standing 2772800662497756896

MojoGrimoire.Elab.consumedIndex_standing 3605553861494635829

MojoGrimoire.Elab.consumedIn_plain 10564535748457194712

MojoGrimoire.Elab.consumedIn_valueOf 16768897910352424991

MojoGrimoire.Elab.elabWrapped_transferred 11085398314586041077
```
