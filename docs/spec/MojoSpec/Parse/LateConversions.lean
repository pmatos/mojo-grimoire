import VersoManual
import MojoGrimoire.Parse.LateConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.LateConversions` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Indices converted late: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.laterIndex MojoGrimoire.Parse.laterIndices
*Rule: when an index is converted.* Let the getter of $`d` take a `U` by value, or as `var`, and let
an `@implicit` initializer of `U` take the integer in `d[1]`. If $`d` has a setter too, `d[1]` is
read when its value is used, and the `U` is made then, right before the getter runs: in
`d[1] + f()`, that is after `f` returns. In `d[1] += 5`, the setter makes a `U` of its own.
An index that is a `U` as written, as in `d[U(1)]`, is made in its turn, and once. So is an
index for a getter that takes it `ref`.
:::

:::readable MojoGrimoire.Parse.laterMethod MojoGrimoire.Parse.laterMethods MojoGrimoire.Parse.hasLateSubscripts MojoGrimoire.Parse.withLater
*Definition: a conversion that waits.* Each `@implicit` initializer with one parameter, borrowed or
`var`, gives its struct a static method that calls it. No program can name this method. Its call is
evaluated as a subscript with a setter is: its argument in its turn, and its body when the value
is used. Only a program that has a struct with a getter and a setter, or a generic
declaration, has such methods.
:::

```pins

MojoGrimoire.Parse.laterIndex 10218258541259382476

MojoGrimoire.Parse.laterIndices 1621291779970099526

MojoGrimoire.Parse.laterMethod 12594204342024177546

MojoGrimoire.Parse.laterMethods 16085015219059967955

MojoGrimoire.Parse.hasLateSubscripts 2639502837055823287

MojoGrimoire.Parse.withLater 13689302537680313314
```
