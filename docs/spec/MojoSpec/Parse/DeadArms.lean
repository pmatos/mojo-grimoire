import VersoManual
import MojoGrimoire.Parse.DeadArms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arms that never run" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.deadArgument MojoGrimoire.Parse.deadArm MojoGrimoire.Parse.markedArms MojoGrimoire.Parse.markedConditional MojoGrimoire.Parse.markedStmt MojoGrimoire.Parse.deadText
*Rule: a number made from a text in an arm that never runs.* When the condition of `a if c else b` is known
before the program runs, as `False` and `1 > 2` are, the call of a number type with one text, given by its position, is
`ambiguousCall` in the arm that is not chosen, however deep it stands in that arm:

```
var x = Int("1") if False else 0  # error
var y = Int("1") if True else 0   # 1
```

Any other call there has the types and the errors that it has elsewhere.
:::

```pins

MojoGrimoire.Parse.deadArgument 3713207424779876722

MojoGrimoire.Parse.deadArm 13744001268424123385

MojoGrimoire.Parse.markedArms 4662168444890274653

MojoGrimoire.Parse.markedConditional 12639192581384786037

MojoGrimoire.Parse.markedStmt 12408485120374308719

MojoGrimoire.Parse.deadText 11826509175947277622
```
