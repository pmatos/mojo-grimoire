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

:::readable MojoGrimoire.Elab.mem_transferredIn MojoGrimoire.Elab.MovedList MojoGrimoire.Elab.transferredArgs_moved MojoGrimoire.Elab.consumedIn_index MojoGrimoire.Elab.consumedList_index MojoGrimoire.Elab.consumedIndex_index
*Lemma: what an input transfers from.* A slot that an expression transfers
from is one that it moves, or that a consuming method moves from, whole or
in part, and a list of operands transfers from the slots that one of them
does. What the `var` arguments of a call transfer, its arguments move. Which
slots consuming methods move from does not depend on which slots the
function owns, nor on whether the expression is in an index.
:::

:::readable MojoGrimoire.Elab.elabExpr_transferred MojoGrimoire.Elab.elabOps_transferred MojoGrimoire.Elab.elabLate_transferred MojoGrimoire.Elab.elabPlaceSum_transferred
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

MojoGrimoire.Elab.MovedList 11788911891140994842

MojoGrimoire.Elab.transferredArgs_moved 7875103792727181071

MojoGrimoire.Elab.consumedIn_index 7258840135670088272

MojoGrimoire.Elab.consumedList_index 14192749374858635161

MojoGrimoire.Elab.consumedIndex_index 5154751816401037557

MojoGrimoire.Elab.elabExpr_transferred 11893645054402516043

MojoGrimoire.Elab.elabOps_transferred 7919213909703003725

MojoGrimoire.Elab.elabLate_transferred 13265070225078171751

MojoGrimoire.Elab.elabPlaceSum_transferred 4247639982491985186

MojoGrimoire.Elab.indexEarlyOf_eq 14012865499066842594

MojoGrimoire.Elab.elabPlace_var 11486248668908741782

MojoGrimoire.Elab.elabPlace_field 3265271168372903072

MojoGrimoire.Elab.elabPlace_transferred 13488752305273143072

MojoGrimoire.Elab.elabPlace_index 14788523451523683506
```
