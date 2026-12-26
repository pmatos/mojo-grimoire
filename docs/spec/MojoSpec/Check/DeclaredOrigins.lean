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

:::readable MojoGrimoire.Check.partsPresent MojoGrimoire.Check.refsPresent
*Rule: the parts in an origin.* A part that an origin names must be there. In
`ref [a.x] T` the type of `a` has a field `x`, or the declaration is
`unknownAttribute`. In `ref [a[0]] T` or `ref [a[i]] T` it is a list, since an array has no
place for its elements alone. `ref [a[]] T` needs a pointer, and is
`noMatchingMethod` for a list. The origin before a parameter names only
parameters that come before it; any other name is `unknownVariable`. A
parameter that is passed by value there is `escapingReference`.
:::

:::readable MojoGrimoire.Check.checkOrigin MojoGrimoire.Check.strayOrigin
*Rule: declared origins.* The origin of a function that returns a
reference names only parameters passed as `read`, `mut`, `ref` or
`var`. Another name that is declared, such as that of a function or of a type,
has no memory origin, $`\mathsf{escapingReference}`, and one that nothing
declares is $`\mathsf{unknownVariable}` (`strayOrigin`). A `read` parameter of a type used by value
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

MojoGrimoire.Check.partsPresent 4738595181445413697

MojoGrimoire.Check.refsPresent 5133350945642556425

MojoGrimoire.Check.checkOrigin 4458845785160313461

MojoGrimoire.Check.strayOrigin 11252522145276307516
```
