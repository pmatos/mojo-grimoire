import VersoManual
import MojoGrimoire.Parse.InstanceRounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The instances of a program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withInstances MojoGrimoire.Parse.inferInstances MojoGrimoire.Parse.instanceRounds
*Rule: the instances a program has.* A program has each instance that one
of its bodies or one of its instances' bodies calls or names as a value, found round by
round, after its other declarations; an instance of a generic method is
one more method of its struct, also when an operator calls it. An instance that calls its function
at a deeper type makes another each round; the rounds are bounded.
The handlers of an instance know the errors that the text of its function can
raise (`withBoundErrors`).
:::

```pins
MojoGrimoire.Parse.withInstances 13663986111087547292

MojoGrimoire.Parse.inferInstances 12212224066433910631

MojoGrimoire.Parse.instanceRounds 590891863419091774
```
