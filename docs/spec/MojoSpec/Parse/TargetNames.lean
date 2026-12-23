import VersoManual
import MojoGrimoire.Parse.TargetNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The scope of a comprehension" =>

:::moduleDocs
:::

The names that a comprehension binds are its own.

:::readable MojoGrimoire.Parse.freshTargets MojoGrimoire.Parse.patternVars MojoGrimoire.Parse.patternVarsIn MojoGrimoire.Parse.eachMark MojoGrimoire.Parse.clauseDepth
*Rule: the scope of a clause.* Each `for` of a comprehension opens a scope that
holds the clauses after it and the element. Its names are new variables that
hide others of the same names there, those of an earlier clause too, and none
of them is known after the comprehension. The iterable stands outside the
scope: `[x for x in x]` visits the elements of the outer `x`.
:::

:::readable MojoGrimoire.Parse.Place.visit MojoGrimoire.Parse.Expr.visit MojoGrimoire.Parse.Expr.listVisit MojoGrimoire.Parse.Stmt.visit
*Definition: replacing parts of a statement.* A replacement takes some of the
expressions in a statement and gives another for each, in the order of the text.
It does not look for more inside an expression that it takes, nor in the
blocks that a statement holds.
:::

```pins
MojoGrimoire.Parse.freshTargets 13148355454444003372

MojoGrimoire.Parse.patternVars 10481920960457514953

MojoGrimoire.Parse.patternVarsIn 16834746847523336966

MojoGrimoire.Parse.eachMark 5823216264055223572

MojoGrimoire.Parse.clauseDepth 10039643084759263334

MojoGrimoire.Parse.Place.visit 17219122466589142295

MojoGrimoire.Parse.Expr.visit 11521980372369736555

MojoGrimoire.Parse.Expr.listVisit 17071364426903994018

MojoGrimoire.Parse.Stmt.visit 6374011933305629772
```
