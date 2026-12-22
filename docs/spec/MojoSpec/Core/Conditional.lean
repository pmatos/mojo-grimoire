import VersoManual
import MojoGrimoire.Core.Conditional
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names for conditional expressions" =>

:::moduleDocs
:::

A conditional expression `a if c else b` has a *condition* `c` and two
*arms*, `a` and `b`. The names of this section are written so that no
program can spell them.

:::readable MojoGrimoire.Core.condCall
*Definition: the conditional as a call.* `a if c else b` is the call
`$if(c, a, b)` until the types of its arms are known. They decide whether
it is a reference to one of two places or a new value.
:::

:::readable MojoGrimoire.Core.condMark MojoGrimoire.Core.isCondValue
*Definition: the value of a conditional.* A conditional that makes a value
makes it in a hidden variable, and the statement that holds the conditional
takes the value from there. The value is no storage: no reference can name
it and no assignment can change it.
:::

:::readable MojoGrimoire.Core.pickMark MojoGrimoire.Core.pickName MojoGrimoire.Core.pickArg?
*Definition: the choice between two places.* `$pick[T](c, a, b)` is a
reference to the place `a` of the type `T` when `c` holds, and to the place
`b` otherwise. The place cannot change through the reference that
`$view[T](c, a, b)` gives.
:::

```pins

MojoGrimoire.Core.condCall 11581967655163352603

MojoGrimoire.Core.condMark 4179801917480119999

MojoGrimoire.Core.isCondValue 11153065856150538094

MojoGrimoire.Core.pickMark 17854013118716544971

MojoGrimoire.Core.pickName 6778744525450928884

MojoGrimoire.Core.pickArg? 14730503537150931676
```
