import VersoManual
import MojoGrimoire.Comptime.Declaration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a declaration is checked for: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declaredConstants MojoGrimoire.Comptime.declaredPromises MojoGrimoire.Comptime.destroyed
*Rule: constants of a declaration.* The type of every constant is checked,
used or not, and that of one with parameters of its own for unknown values of
them. A struct with a trait must have each constant that the trait
promises without a value, of the type that it promises, or it is
`traitConformance`. A field whose type is a parameter, or a list or an array of
it, needs a bound that says how
to destroy it, such as `Deinitable`. In the value of a constant, its own claims
are known to hold.
:::

```pins
MojoGrimoire.Comptime.declaredConstants 1715584724133886462

MojoGrimoire.Comptime.declaredPromises 4331371012323338093

MojoGrimoire.Comptime.destroyed 5496168256922207443
```
