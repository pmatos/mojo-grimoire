import VersoManual
import MojoGrimoire.Core.ProgramFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Facts about a whole program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.repeats
*Whether a name is repeated.* Two or more functions of the program have it.
:::

:::readable MojoGrimoire.Core.declaresInit
*Whether a struct declares a copy or a move initializer.* A program in which
none does copies and moves each value as it is.
:::

:::readable MojoGrimoire.Core.readsLate
*Whether some parts are read late.* Some struct of the program has the methods
for it.
:::

:::readable MojoGrimoire.Core.bodyProgram
*Rule: constants do not move.* Where a constant's value is made, a struct has no move initializer, since
the value was computed before the program runs.
:::

```pins
MojoGrimoire.Core.declaresInit 16580581977765240897

MojoGrimoire.Core.repeats 13509520608891842315

MojoGrimoire.Core.readsLate 17351282132628989137

MojoGrimoire.Core.bodyProgram 873665694050779734
```
