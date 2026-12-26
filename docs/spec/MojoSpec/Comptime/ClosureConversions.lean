import VersoManual
import MojoGrimoire.Comptime.ClosureConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions of closures by initializers with brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.convertsOpenly MojoGrimoire.Comptime.closureAs MojoGrimoire.Comptime.mayHoldClosure
*Rule: where a closure converts.* A struct `S` with an `@implicit` initializer that has parameters in
brackets, such as `[F: def() -> Int](out self, f: F)`, takes a closure where an `S` is expected, whatever the
closure captured, as `S(c)` does. So it converts in each element of a list and in each arm of a conditional
expression, unless the arms are two different closures, which have no type in common. When no initializer takes it, it is
`typeMismatch`. A `lambda` that is itself an argument of a call does not convert: `g(lambda: 1)` is
`typeMismatch`, though `var s: S = lambda: 1` and `g(c)` with a variable `c` that holds the closure are valid.
:::

:::readable MojoGrimoire.Comptime.closureArgs MojoGrimoire.Comptime.closureCall MojoGrimoire.Comptime.closureStmt
*Definition: where a type is expected.* An argument has the type of its parameter, when the name that
is called has one declaration. The value of a declaration has the type written there, that of an
assignment the type of its target, and that of a `return` the type of the result.
:::

```pins
MojoGrimoire.Comptime.convertsOpenly 8645903368818709989

MojoGrimoire.Comptime.closureAs 1458699473688934509

MojoGrimoire.Comptime.mayHoldClosure 6737553412929794362

MojoGrimoire.Comptime.closureArgs 6935149730022839982

MojoGrimoire.Comptime.closureCall 16847558190411682657

MojoGrimoire.Comptime.closureStmt 1683557080084637083
```
