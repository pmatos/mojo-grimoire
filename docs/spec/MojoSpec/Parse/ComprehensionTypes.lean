import VersoManual
import MojoGrimoire.Parse.ComprehensionTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a comprehension" =>

:::moduleDocs
:::

Some questions about a statement need only the types of its parts.

:::readable MojoGrimoire.Parse.standIn MojoGrimoire.Parse.BodyScope.typedStandIn
*Definition: the type of a comprehension.* Where nothing expects a type, a list
comprehension is a list of the type that `var y = e` gives `y`, with the names
of its clauses in scope. A variable of that type stands for the comprehension
where only types matter. So does one of the type of the list for `List(e)`
when a loop makes it.
:::

:::readable MojoGrimoire.Parse.Stmt.makesLists
*Definition: a statement that makes a list.* Its own expressions hold a
comprehension, or a list made of one argument.
:::

:::readable MojoGrimoire.Parse.Stmt.comprehensions
*Definition: the comprehensions of a statement.* These are the ones in its own
expressions that no other of them holds, in the order of the text.
:::

```pins
MojoGrimoire.Parse.standIn 13801021897882737845

MojoGrimoire.Parse.BodyScope.typedStandIn 16828041797905237038

MojoGrimoire.Parse.Stmt.makesLists 11804980923223922130

MojoGrimoire.Parse.Stmt.comprehensions 2507953995303506544
```
