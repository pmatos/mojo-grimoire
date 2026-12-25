import VersoManual
import MojoGrimoire.Parse.ChainValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The values in a chain of assignments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.chainValue
*Rule: the value of an element.* In `a = xs[0] = 5` the target `a` takes the element `xs[0]`, when the
container gives a reference to it. Where a setter stores the element, as in a dictionary, the
assignment has no value, and `a` takes $`\mathsf{None}`.
:::

:::readable MojoGrimoire.Parse.chainLine
*Rule: a type after a place.* `p: T` asks that $`p` can change: `immutablePlace` for a parameter that
is read and for an element of one. An element is found, with the calls that this needs, and
then not used. A name of a function of the prelude that stands alone, as in `print`, does nothing.
:::

```pins

MojoGrimoire.Parse.chainValue 5531422536332161851

MojoGrimoire.Parse.chainLine 1371557691938221190
```
