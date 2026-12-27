import VersoManual
import MojoGrimoire.Check.DeclaredOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declared origins" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.registerOrigins
*Rule: register-passable origins.* After all origin names resolve,
naming a register-passable `mut` or `var` parameter is
`escapingReference`. This includes a `read` parameter of a struct
declaring `RegisterPassable`, and one whose type is a type parameter
(`registerOrigin`). The rule applies at a
use and at a declaration whose predecessors resolve cleanly. A parameter
with an origin of its own, `ref [o] a: T`, has a place whatever its type.
:::

:::readable MojoGrimoire.Check.originNameError
*Rule: the error of a name in an origin.* A name in `ref [o] T` that is no parameter of the function
is `unknownVariable` when nothing has it; a field or a method of the struct around
it is no such name without `self.`. An overloaded function is `ambiguousCall`. A type,
a trait, a constant, a parameter in brackets, `True`, `None` and a function declared once are
known, but have no place in memory: `escapingReference`. So is any expression that is no
place, but for a name in it that nothing has.
:::

:::readable MojoGrimoire.Check.partsPresent MojoGrimoire.Check.refPresent MojoGrimoire.Check.refsPresent
*Rule: the parts in an origin.* A part that an origin names must be there. In
`ref [a.x] T` the type of `a` has a field `x`, or the declaration is
`unknownAttribute`. In `ref [a[0]] T` or `ref [a[i]] T` it is a list or an array, or a value of a
struct such as a dictionary whose `__getitem__` returns a reference and takes such an index. `ref [a[]] T` needs a pointer, and is
`noMatchingMethod` for a list. The origin before a parameter names only
parameters that come before it; any other name has the error that it has in the
origin of a result (`originNameError`). A
parameter that is passed by value there is `escapingReference`. These errors come after
that of the parameter's type, and before those of the next parameter.
:::

:::readable MojoGrimoire.Check.checkOrigin
*Rule: declared origins.* The origin of a function that returns a
reference names only parameters passed as `read`, `mut`, `ref`,
`var` or `deinit`. Another name that is declared, such as that of a function or of a type,
has no memory origin, $`\mathsf{escapingReference}`, and one that nothing
declares is $`\mathsf{unknownVariable}` (`originNameError`). A `read` parameter of a type used by value
(`byValueIn`), such as $`\mathsf{Int}` or a `TrivialRegisterPassable`
struct, is passed by value and has no memory origin, which is
$`\mathsf{escapingReference}`: where a body first uses the function,
always, and at its own place, when what Mojo resolves first resolves
cleanly (`resolvesBefore`). Mojo finds such a parameter as it resolves the origin's
names in order, until a name it does not know, once it has resolved the
types of the parameters and the result, and before the other
parameters' conventions. Where a reference result is allowed, its type may
be $`\mathsf{None}`, but the body has no location of that type to return.
The parameters that the origin of a returned pointer names are subject to the
same rule. An untracked origin names no parameter and is always allowed.
:::

```pins
MojoGrimoire.Check.registerOrigins 12356715890839215817

MojoGrimoire.Check.partsPresent 9612153689867960601

MojoGrimoire.Check.refsPresent 14948038369056087263

MojoGrimoire.Check.checkOrigin 4846058091029816933

MojoGrimoire.Check.refPresent 1479624972516206722

MojoGrimoire.Check.originNameError 5317295571732764940
```
