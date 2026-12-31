import VersoManual
import MojoGrimoire.Comptime.Declaration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The constants of a declaration: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.checkBounded MojoGrimoire.Comptime.declaredConstants
*Rule: constants of a declaration.* The type of every constant is checked,
used or not, and that of one with parameters of its own for unknown values of
them. In the value of a constant, its own claims are known to hold.
One that is bounded by traits, `comptime E: K = Int`, is a type that has them, or it
is `typeMismatch`.
:::

```pins
MojoGrimoire.Comptime.declaredConstants 10090406760546707287

MojoGrimoire.Comptime.checkBounded 13687290025803831741
```
