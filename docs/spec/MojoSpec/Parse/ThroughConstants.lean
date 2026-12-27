import VersoManual
import MojoGrimoire.Parse.ThroughConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a type gives through a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.runsNothing MojoGrimoire.Parse.constantThrough?
*Rule: a constant named on a value.* What a type alone gives may be named on any value of the type: on
an element, on what a call returns, or on another constant, as in `Int.MAX.MIN`. The value itself is not read. But a subscript or a call that
leads to it runs first. A variable is not looked at by this rule: its type gives the constant by itself.
:::

```pins
MojoGrimoire.Parse.runsNothing 4698950558263802875

MojoGrimoire.Parse.constantThrough? 5134935360793308324
```
