import VersoManual
import MojoGrimoire.Comptime.ResultOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "References as results of closures: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.outerNames MojoGrimoire.Comptime.knownOrigins
*Definition: the names in an origin.* The origin of the result of a function inside
another, `ref[x] T`, names its own parameters, and the variables of the function around it.
A name that nothing declares is `unknownVariable`.
:::

:::readable MojoGrimoire.Comptime.refersTo MojoGrimoire.Comptime.unreached
*Rule: which variables a closure can return.* It can return a reference to a variable
that it captures by `mut` or by `ref`, by the default of its list too, and to one that
its list names by `imm`. When only the default `imm` captures it, it must be a
parameter that the function around it cannot change, one passed by `read` or by `ref`. The closure has no such variable when it holds a copy of it or does not
capture it.
:::

:::readable MojoGrimoire.Comptime.awayName MojoGrimoire.Comptime.takenAway MojoGrimoire.Comptime.resultOrigin MojoGrimoire.Comptime.originMarkers
*Rule: the reference returned.* A reference to a captured variable leads to the variable
itself, whatever its type, so that a store through the result of a call changes it.
Nothing can change a variable captured by `imm` through it (`immutablePlace`). Where the
closure has no such variable, whatever its body returns lies outside the origin
(`escapingReference`), and the use of a variable that is not captured is
`notCaptured`.
:::

:::readable MojoGrimoire.Comptime.withRaisingResult
*Rule: a closure that raises returns no reference.* A closure that is declared `raises`, with any
type of errors, `raises Never` too, cannot have a reference as its result. That is `typeMismatch`, after
the errors of its body and whether or not anything calls it. A nested function that is no closure can
return one.
:::

```pins
MojoGrimoire.Comptime.outerNames 487330975802744181

MojoGrimoire.Comptime.knownOrigins 3586380613976984764

MojoGrimoire.Comptime.refersTo 13122200425792516160

MojoGrimoire.Comptime.unreached 896903107785838547

MojoGrimoire.Comptime.awayName 15541507307369692318

MojoGrimoire.Comptime.takenAway 11706088072438580407

MojoGrimoire.Comptime.resultOrigin 3853788865789877984

MojoGrimoire.Comptime.originMarkers 12938621418807144277

MojoGrimoire.Comptime.withRaisingResult 10128007325804813004
```
