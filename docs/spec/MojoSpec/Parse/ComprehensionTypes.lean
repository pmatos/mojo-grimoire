import VersoManual
import MojoGrimoire.Parse.ComprehensionTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a comprehension" =>

:::moduleDocs
:::

Some questions about a statement need only the types of its parts.

:::readable MojoGrimoire.Parse.BodyScope.typedStandIn
*Definition: the type of a comprehension.* The type that a comprehension
has where nothing expects one is found with the names of its clauses in scope. A
variable of that type stands for the comprehension where only types matter.
:::

:::readable MojoGrimoire.Parse.Stmt.comprehensions
*Definition: the comprehensions of a statement.* These are the ones in its own
expressions that no other of them holds, in the order of the text.
:::

```pins
MojoGrimoire.Parse.BodyScope.typedStandIn 11833864000190670019

MojoGrimoire.Parse.Stmt.comprehensions 13798489511976468484
```
