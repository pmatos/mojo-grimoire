import VersoManual
import MojoGrimoire.Parse.StoredTarget
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops that assign to a place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isStored MojoGrimoire.Parse.storedTarget
*Definition: a loop that assigns to a place.* In `for f(i) in xs`, the target is any
expression, which each round finds as the place of a target like `xs[0]`. So the calls
in it run once in each round.
A literal, or what a call returns by value, is no place to assign to:
`immutablePlace`. When no `in` follows, the target is a pattern or a longer expression instead (`loopPattern`).
:::

```pins
MojoGrimoire.Parse.storedTarget 5381740724504814874

MojoGrimoire.Parse.isStored 4399845273080579209
```
