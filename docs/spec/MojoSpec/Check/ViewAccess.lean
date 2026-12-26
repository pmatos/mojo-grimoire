import VersoManual
import MojoGrimoire.Check.ViewAccess
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views and the places they show" =>

:::moduleDocs
:::

A view follows the rules of a reference to an element of its list. It is
valid while such a reference is, and it keeps the list alive. In two things
it differs from a reference: every use of it counts as an access of what it
shows, and a variable that holds it can be assigned another view.

:::readable MojoGrimoire.Check.namedOrigin
*Definition: the places that a view names.* The type of a view names what it shows by the
variable, the fields and the elements on the way there, without their indices. Where a function
returned the list, the type names the origin that the function declares, whatever part of
it the list is. A place that is named twice counts once.
:::

:::readable MojoGrimoire.Check.assignView
*Definition: the assignment of a view.* An assignment to a variable that
holds a view makes it show other elements, and writes no element. The new
view must have the same type. It may name fewer places than the variable
(`namedOrigin`), which may show one of several lists, but no others, and it must be able to change its
elements if the variable can. The variable is valid afterwards, also when its old
elements are gone. A parameter that is a view can be assigned only when it
is `var` or `mut`.

A list is converted to a view first, and so is a view that can change its elements, for a variable
that only reads. Then both must name exactly the same places. With `var q = a[:] if c else b[:]`,
the assignment `q = a[:]` is valid and `q = a` is `unprovenConstraint`.

The error is `typeMismatch` where no conversion exists: for a variable that can change its elements,
which takes no other view and no list that cannot change. It is `unprovenConstraint` where one exists,
but nothing shows that it gives the origin that the variable needs. A list of views has no
conversion.

Two origins that a caller gives are not known to be the same. So in a function with the
parameters `var a: Span[T, _]` and `b: Span[T, _]`, `a = b` is `unprovenConstraint`, while
a view with an origin that the function does know is `typeMismatch`.
:::

```pins
MojoGrimoire.Check.namedOrigin 18191672582920413092

MojoGrimoire.Check.assignView 14064193905895759573
```
