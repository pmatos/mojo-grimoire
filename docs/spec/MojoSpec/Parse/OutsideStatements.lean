import VersoManual
import MojoGrimoire.Parse.OutsideStatements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "One statement outside the subset by its types" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TypedScope.assigned
*Assigning to a member that nothing changes.* In the target of an assignment to a
method, a constant or a type, the value that it is named on alone is examined for
constructs outside the subset. The assignment gives `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.outsideOperatorWrite MojoGrimoire.Parse.inOperatorResult MojoGrimoire.Parse.writeOutside MojoGrimoire.Parse.Stmt.ownTypedOutside
*Definition: in a statement.* A statement's own
expressions are walked, the target of an assignment included, but not
the blocks it holds. A target is
walked as `assigned` says. A write, augmented or not, to a field or an
element of an operator's result lies outside the subset
(`inOperatorResult`).
A declaration can lie outside it for the pointers that its variable holds.
:::

```pins
MojoGrimoire.Parse.TypedScope.assigned 16392419149476932084

MojoGrimoire.Parse.outsideOperatorWrite 17770143067287400276

MojoGrimoire.Parse.inOperatorResult 667119427043502957

MojoGrimoire.Parse.writeOutside 14460647956212590308

MojoGrimoire.Parse.Stmt.ownTypedOutside 15718980913359310437
```
