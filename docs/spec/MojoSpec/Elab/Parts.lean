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

:::moduleDocs (fingerprint := "15065534926952833661")
:::

The assigned parts of a function body.

A proper part of a variable, a field or a field of one, is a slot of its
own when the body assigns it while it may already hold a value: the
assignment replaces that value, which then dies at its last use, and that
use may lie before the assignment. A scan of the body finds those parts.
It follows, for each variable, the paths that may hold a value and those
whose value was moved away, so that a struct built field by field, whose
fields hold nothing before their first assignment, keeps them until the
variable dies. A place on a line of its own, and $`p\,\hat{}` there, move
nothing but what their index expressions transfer.

:::readable MojoGrimoire.Elab.underField MojoGrimoire.Elab.orderPaths MojoGrimoire.Elab.Scan MojoGrimoire.Elab.markHeld MojoGrimoire.Elab.markEmpty MojoGrimoire.Elab.fillEmpty MojoGrimoire.Elab.holdsAbove MojoGrimoire.Elab.emptyExpr MojoGrimoire.Elab.scanStmt MojoGrimoire.Elab.startHeld MojoGrimoire.Elab.orderedParts MojoGrimoire.Elab.assignedParts (fingerprint := "13479406718096519161")
*Definition: the assigned parts of a body.* Which proper parts of a
value can be slots of their own is decided by scanning the body
(`scanStmt`, `Scan`). The scan carries, for each variable, the paths that
may already hold a value (`held`) and those that may be empty (`empty`):
a `var` or `mut` parameter starts held whole (`startHeld`), an `out`
parameter such as `self` starts empty, and a declaration with a value
marks its variable held. After an `if`, a path holds a value when both
branches leave it held, and may be empty when either branch empties it. An assignment to a path that may hold a value at
that point (`holdsAbove`) is the only one that can replace a value, so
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
