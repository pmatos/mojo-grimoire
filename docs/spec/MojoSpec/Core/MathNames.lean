import VersoManual
import MojoGrimoire.Core.MathNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions with some known results: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.knownMath MojoGrimoire.Core.knownFunctions MojoGrimoire.Core.knownPairFunctions
*Definition: the functions with some known results.* `hypot` and `atan2` take two numbers, and the
others take one. For which numbers their results are known is the subject of the section on
exact results.
:::

:::readable MojoGrimoire.Core.mathFunctions
*Definition: the functions of `std.math`.* A program has them only when it imports them, and may
otherwise use their names for its own.
:::

```pins
MojoGrimoire.Core.mathFunctions 15063513151380821638

MojoGrimoire.Core.knownMath 18303377837397405812

MojoGrimoire.Core.knownFunctions 1851471708551950073

MojoGrimoire.Core.knownPairFunctions 15824980484727410258
```
