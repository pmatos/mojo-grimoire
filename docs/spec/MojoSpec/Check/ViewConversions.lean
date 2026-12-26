import VersoManual
import MojoGrimoire.Check.ViewConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views among overloads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.viewConversions?
*Rule: views among overloads.* A view fits a parameter `Span[T, _]` for free, whatever it
may do to its elements. It fits a `MutSpan[T, _]` for free if it may change them, and not at
all otherwise. It fits an `ImmSpan[T, _]` for free if it may not change them, and as a converted
value otherwise. As `Span[T, _]` leaves two parameters open and the other two leave one, the
narrower type wins where both are free.
:::

:::readable MojoGrimoire.Check.misfitPointer (pin := MojoGrimoire.Check.pointerMismatch)
*Rule: a pointer that does not convert.* Where a variable, a place or a result
takes a pointer that does not convert to its type, the error is
`typeMismatch`, or, when only the origins differ and the expected pointer can
only read, `unprovenConstraint`. The same holds for two tuples whose types differ only in origins. For a text for C the
error is always `typeMismatch`.
:::

:::readable MojoGrimoire.Check.misfitOf
*Rule: a list where a view is wanted.* A list given to a place of the type
`Span[T, origin_of(p)]` becomes a view by an initializer. When its elements are of type
$`T` and lie elsewhere than in $`p`, the error is `unprovenConstraint`. A view of other
elements is `typeMismatch`.
:::

:::readable MojoGrimoire.Check.viewBindings
*Definition: what a view binds.* A call binds the origin of a view that a parameter takes, and, where the type
leaves it open, whether the view may change what it shows. A `StringSpan` leaves both open.
:::

```pins
MojoGrimoire.Check.misfitPointer 10611532963199487944

MojoGrimoire.Check.misfitOf 9873914001142318794

MojoGrimoire.Check.viewConversions? 9969994604698828726

MojoGrimoire.Check.pointerMismatch 3460942851739720950

MojoGrimoire.Check.viewBindings 4754555457478777622
```
