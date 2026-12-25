import VersoManual
import MojoGrimoire.Comptime.Levels
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Levels of inlining: readable blocks" =>

:::moduleDocs
:::

A decorator `@inline(e)` may compute its level, as in `@inline(LEVEL)` with a
constant `LEVEL`, or `@inline(l)` with a parameter in brackets
`l: InlineLevel`.

:::readable MojoGrimoire.Comptime.levelOf? MojoGrimoire.Comptime.namedLevels
*Rule: the value of a level.* The expression is computed as a constant of the type
`InlineLevel`, in the scope of the declaration, once for each set of values of the
parameters in brackets. A value of another type is `typeMismatch`, so
`@inline(3)` is an error. The level found takes the place of the expression, and
the rules for decorators then see it as if it were written there.
Errors in the expression are those of the declaration, whether or not anything
calls it. Where the level depends on a parameter in brackets, the declaration
itself is checked without the decorator, and so is a function inside another.
:::

```pins
MojoGrimoire.Comptime.levelOf? 999306966951961487

MojoGrimoire.Comptime.namedLevels 15803830344372615590
```
