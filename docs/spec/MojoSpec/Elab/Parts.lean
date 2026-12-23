import VersoManual
import MojoGrimoire.Elab.Parts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Parts`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The assigned parts of a body: readable blocks" =>

:::moduleDocs
:::

The assigned parts of a function body.

A proper part of a variable, a field or a field of one, is a slot of its
own when the body assigns it while it may already hold a value: the
assignment replaces that value, which then dies at its last use, and that
use may lie before the assignment. A scan of the body finds those parts.
It follows, for each variable, the paths that may hold a value and those
whose value was moved away, so that a struct built field by field, whose
fields hold nothing before their first assignment, keeps them until the
variable dies. The parts of a loop are those that its second iteration
assigns, from the paths that the first one leaves. A place on a line of
its own, and $`p\,\hat{}` there, move nothing but what their index
expressions transfer.

:::readable MojoGrimoire.Elab.underField MojoGrimoire.Elab.orderPaths MojoGrimoire.Elab.Scan MojoGrimoire.Elab.markHeld MojoGrimoire.Elab.markEmpty MojoGrimoire.Elab.fillEmpty MojoGrimoire.Elab.holdsAbove MojoGrimoire.Elab.emptyAfterIf MojoGrimoire.Elab.emptyExpr MojoGrimoire.Elab.stateStmt MojoGrimoire.Elab.stateBlock MojoGrimoire.Elab.scanStmt MojoGrimoire.Elab.startHeld MojoGrimoire.Elab.orderedParts MojoGrimoire.Elab.assignedParts
*Definition: the assigned parts of a body.* Which proper parts of a
value can be slots of their own is decided by scanning the body
(`scanStmt`, `Scan`). The scan carries, for each variable, the paths that
may already hold a value (`held`) and the moves that still leave a path
empty (`empty`):
a `var` or `mut` parameter starts held whole (`startHeld`), an `out`
parameter such as `self` starts empty, and a declaration with a value
marks its variable held. After an `if`, a path may hold a value when
either branch leaves it held. A return ends the scan of the branch,
which contributes no paths to a later assignment. When both arms
return, the rest of the block is unreachable. An earlier move rules out replacement only when neither branch
can supply a value at the path (`emptyAfterIf`). If only one branch
fills a field that a later assignment replaces, the value dies at its
last use in that branch. A release on a branch edge checks that the
field is present before destroying it.
A loop may not run, so after it the paths are as they were before it.
The parts that a loop assigns are those that its second iteration
assigns: the second iteration starts from the paths that the first one
leaves (`stateStmt`), and replaces what the first one stored. An
assignment to a path that may hold a value at that point (`holdsAbove`) is the only one that can replace a value, so
only that path becomes an assigned part; this keeps the unread fields of
a struct built field by field from dying at their initialization. The
assigned paths are put in field order (`orderPaths`), a field's own path
before those inside it and each field before the one declared after it
(`orderedParts`), and `assignedParts` gives the parts of a body. The
functions of the scan are `markHeld`, `markEmpty` and `fillEmpty` for the
held and empty sets, `emptyExpr` for the paths an expression leaves
empty, and `underField` for the paths inside a field. A place on a line of
its own, and $`p\,\hat{}` there, leave empty only what their index
expressions move away, since they move nothing else.
:::

:::readable MojoGrimoire.Elab.scanStmt_state MojoGrimoire.Elab.scanBlock_state MojoGrimoire.Elab.scanStmt_whileLoop
*Theorem: the loop's second iteration.* The paths that the scan leaves
after a statement or a block are those that `stateStmt` and `stateBlock`
find, including whether every path returns. So the parts that a loop assigns are
those that a second scan of its body assigns, starting from the paths
that a first scan of its body leaves.
:::

```pins
MojoGrimoire.Elab.underField 5708021022307329297

MojoGrimoire.Elab.orderPaths 933290707244497661

MojoGrimoire.Elab.Scan 12541922720513358550

MojoGrimoire.Elab.markHeld 7216002450860010654

MojoGrimoire.Elab.markEmpty 1604167415992952562

MojoGrimoire.Elab.fillEmpty 8466209548962807536

MojoGrimoire.Elab.holdsAbove 15117808244710943472

MojoGrimoire.Elab.emptyAfterIf 16650600851591397571

MojoGrimoire.Elab.emptyExpr 884720151672692553

MojoGrimoire.Elab.stateStmt 4926104437633775061

MojoGrimoire.Elab.stateBlock 7391853243655789477

MojoGrimoire.Elab.scanStmt 6183083795149615455

MojoGrimoire.Elab.startHeld 5831672565207977283

MojoGrimoire.Elab.orderedParts 8515483552217040741

MojoGrimoire.Elab.assignedParts 17466241921199824249

MojoGrimoire.Elab.scanStmt_state 10120547253320170368

MojoGrimoire.Elab.scanBlock_state 1038158648688258215

MojoGrimoire.Elab.scanStmt_whileLoop 6932559453899904552
```
