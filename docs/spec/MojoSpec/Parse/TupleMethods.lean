import VersoManual
import MojoGrimoire.Parse.TupleMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods of tuples" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.tuplePart MojoGrimoire.Parse.tupleComparison MojoGrimoire.Parse.tupleEquality MojoGrimoire.Parse.tupleOrder
*Rule: comparisons of tuples.* `==` and `!=` compare the elements in order
and stop at the first pair that differs. `<`, `<=`, `>` and `>=` are
lexicographic: the first pair of elements that differ decides, and tuples
without one are equal. Both tuples have the same type.
:::

:::readable MojoGrimoire.Parse.tupleWriter
*Rule: the text of a tuple.* A tuple is written as its elements between
parentheses, separated by a comma and a space. A tuple of one element has a
comma after it, `(7,)`, and the empty tuple is `()`. There is an empty piece
after the first parenthesis and another before what follows the last element.
:::

```pins
MojoGrimoire.Parse.tuplePart 3580742161669009174

MojoGrimoire.Parse.tupleComparison 7362675288113613462

MojoGrimoire.Parse.tupleEquality 14746945021260389601

MojoGrimoire.Parse.tupleOrder 4713019183683452646

MojoGrimoire.Parse.tupleWriter 9293986706815566267
```
