import VersoManual
import MojoGrimoire.Parse.Unpacking
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of unpacking" =>

:::moduleDocs
:::

A pattern on the left of `=`, or after `for`, names the parts of a tuple.

:::readable MojoGrimoire.Parse.unpackPart MojoGrimoire.Parse.unpackPart? MojoGrimoire.Parse.stmtPart? MojoGrimoire.Parse.partsOf MojoGrimoire.Parse.patternSplit
*Definition: the parts of a tuple.* `var a, b = e` stands for a hidden
variable that holds the tuple, and one statement for each part in the order
of the text: `a` takes the element 0 of the hidden variable and `b` the
element 1. The statements of one pattern are those that take an element of
such a variable, right after the one that declares it.
:::

:::readable MojoGrimoire.Parse.PatternKind MojoGrimoire.Parse.PatternKind.bind MojoGrimoire.Parse.assigns
*Definition: what a pattern binds.* A `var` pattern declares a variable for
each name, a `ref` pattern binds a reference to each element, and a pattern
with neither assigns each element to a place that exists. The name `_`
takes an element and binds nothing.
:::

:::readable MojoGrimoire.Parse.varPart MojoGrimoire.Parse.refPart
*Definition: a part with a word of its own.* In `a, var b = e` the pattern
assigns to the place $`a`, and the `var` before $`b` declares $`b` alone. A
`ref` before a part binds that part alone. Before a nested pattern, a `var`
declares each of its names.
:::

:::readable MojoGrimoire.Parse.unpackInto MojoGrimoire.Parse.unpackDepth MojoGrimoire.Parse.unpackStmts
*Definition: nested patterns.* In `var a, (b, c) = e` the second element is
taken into a hidden variable of its own, and `b` and `c` are the parts of
that one. The parts of a nested pattern are taken after all of those of the
pattern around it. `var a, b: Tuple[A, B] = e` gives the tuple its type.
:::

:::readable MojoGrimoire.Parse.targetName
*Definition: a loop into a place.* `for s.a in xs` stores each element into
the place $`s.a`, which keeps the last one after the loop.
:::

```pins

MojoGrimoire.Parse.unpackPart 6233885443087014337

MojoGrimoire.Parse.unpackPart? 12578709570838182157

MojoGrimoire.Parse.stmtPart? 3139491156050859055

MojoGrimoire.Parse.partsOf 17866528824818765070

MojoGrimoire.Parse.patternSplit 11509554235293618802

MojoGrimoire.Parse.PatternKind 15555986247475973936

MojoGrimoire.Parse.PatternKind.bind 16710540365558773094

MojoGrimoire.Parse.assigns 7140273803455567890

MojoGrimoire.Parse.unpackInto 12866075695687941644

MojoGrimoire.Parse.unpackDepth 14593545953743574491

MojoGrimoire.Parse.unpackStmts 4918982978715944948

MojoGrimoire.Parse.varPart 5390914685092142969

MojoGrimoire.Parse.refPart 15702186107570295399

MojoGrimoire.Parse.targetName 9545657258744243149
```
