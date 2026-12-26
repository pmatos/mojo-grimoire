import VersoManual
import MojoGrimoire.Core.IndexExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Indexes in origins" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.IndexExpr
*Definition: an index in an origin.* The index in `origin_of(xs[i + 1])` is a literal, a variable, or an operation on
such values: a field, an element, a slice, a call of a function or a method, an operator, a conditional value, a list or
a tuple. A set stands for the list of its elements. A subscript with several arguments, or with a name for one, has them
as a call does.
:::

:::readable MojoGrimoire.Core.IndexExpr.reads
*Definition: an index that reads a variable.* Its value is known only when the program runs.
:::

:::readable MojoGrimoire.Core.IndexExpr.show
*Definition: the text of an index.* An index is written as Mojo writes it, with the parentheses that show the order of
its operators.
:::

:::readable MojoGrimoire.Core.IndexExpr.words MojoGrimoire.Core.IndexExpr.ofWords
*Definition: an index in a name.* The type of a struct with origin parameters names its origins, and with them an index
that the program wrote, as a list of words. The words give the index back.
:::

:::readable MojoGrimoire.Core.indexFunctions
*Definition: the library's functions in an index.* An index may call `len`, `abs`, `min`, `max`, `String`, `Bool` and the
types of numbers. A call of any other function of the library is outside the subset there.
:::

```pins
MojoGrimoire.Core.IndexExpr 7193771769073592237

MojoGrimoire.Core.IndexExpr.reads 1311629614434533771

MojoGrimoire.Core.IndexExpr.show 1161582376174593595

MojoGrimoire.Core.IndexExpr.words 5126017270688455401

MojoGrimoire.Core.IndexExpr.ofWords 9072424675048991015

MojoGrimoire.Core.indexFunctions 7916953631185996855
```
