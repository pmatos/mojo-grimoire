import VersoManual
import MojoGrimoire.Core.Conventions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conventions that are computed: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.conventionName MojoGrimoire.Core.conventionNames MojoGrimoire.Core.conventionValue?
*Definition: the names of the conventions.* `"C"` and `"c"` name the conventions of C, `"Mojo"`
and `"mojo"` those of every other function. The members of `CallingConvention` are `c`
and `mojo`.
:::

:::readable MojoGrimoire.Core.withConventions
*Definition: the convention of a function.* Once the value of its `abi(e)` is known, the function has that
convention in its type, and nothing else is left of $`e`.
:::

```pins
MojoGrimoire.Core.conventionName 6348720894887504490

MojoGrimoire.Core.conventionNames 9471974293211390522

MojoGrimoire.Core.conventionValue? 604462987376869521

MojoGrimoire.Core.withConventions 623490724432495887
```
