import VersoManual
import MojoGrimoire.Elab.LiveHeld
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveHeld`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint. The build fails when the Lean changes under it.
-/

#doc (Manual) "Parts held at last use: readable blocks" =>

:::moduleDocs
:::

Suppose a statement reads a field of a variable for the last time. If
that variable still holds an assigned part in another field, that part
dies with the variable. The slots used by the statement tell which such
parts to keep live.

:::readable MojoGrimoire.Elab.addParts MojoGrimoire.Elab.addParts_eq MojoGrimoire.Elab.heldFrom MojoGrimoire.Elab.heldFrom_eq
*Definition and property.* Let $`U` be the slots used by a simple statement,
$`A` the slots live after it and $`K` the slots of $`A` carried through the
statement. The slots in $`K` already occur in $`A`, so
$`(U \cup K) \setminus A = U \setminus A`. The two sides agree as
lists. For each assigned part, keep it live if it lies below a slot of
this difference and the statement does not define the part. Add those
parts in field order to the live slots. An empty list of parts leaves the
live slots unchanged.
:::

:::readable MojoGrimoire.Elab.union_group_places
*Property.* Grouping the uses of the value of an assignment with the
uses of its destination before joining them to the live slots gives
the same list as adding the two in turn, destination first.
:::

:::readable MojoGrimoire.Elab.liveHeld MojoGrimoire.Elab.blockHeld
*Definition.* A declaration or an assignment removes the slots it
defines from those it carries through. When an assignment reads the old
value of the slot it replaces, the parts that old value holds are live
before the assignment, even where the new value is live after it.
A `return` and a `raise` take as the slots live after them those live where
they go. At a branch or a loop the separate continuations determine
which slots die on each path. A loop whose test is never false has no path
from the test to what follows it, and the body of one whose test is never true does not run.
:::

:::readable MojoGrimoire.Elab.liveHeld_eq MojoGrimoire.Elab.blockHeld_eq MojoGrimoire.Elab.liveStmt_eq_liveHeld MojoGrimoire.Elab.liveBlock_eq_blockHeld
*Property.* For every statement and every block, the two rules give
exactly the same ordered list of live slots. This includes uses through
references, and holds even when a slot occurs more than once.
:::

```pins
MojoGrimoire.Elab.addParts 7072674890229495389

MojoGrimoire.Elab.addParts_eq 5550674074813729285

MojoGrimoire.Elab.heldFrom 17121782142821652567

MojoGrimoire.Elab.heldFrom_eq 12131898734103128371

MojoGrimoire.Elab.union_group_places 1261173079470099709

MojoGrimoire.Elab.liveHeld 17714038546524757964

MojoGrimoire.Elab.blockHeld 4894623323133988017

MojoGrimoire.Elab.liveHeld_eq 8530311686698627657

MojoGrimoire.Elab.blockHeld_eq 7229255334922659494

MojoGrimoire.Elab.liveStmt_eq_liveHeld 10546927564323919550

MojoGrimoire.Elab.liveBlock_eq_blockHeld 9333230717388119717
```
