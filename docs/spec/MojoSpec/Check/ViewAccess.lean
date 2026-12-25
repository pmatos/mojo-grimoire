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

:::readable MojoGrimoire.Check.assignView
*Definition: the assignment of a view.* An assignment to a variable that
holds a view makes it show other elements, and writes no element. The new
view must have the same type, which includes the origin and whether it can
change its elements. A place that an origin names twice counts once. The variable is valid afterwards, also when its old
elements are gone. A parameter that is a view can be assigned only when it
is `var` or `mut`.

Two origins that a caller gives are not known to be the same. So in a function with the
parameters `var a: Span[T, _]` and `b: Span[T, _]`, `a = b` is `unprovenConstraint`, while
a view with an origin that the function does know is `typeMismatch`.
:::

```pins
MojoGrimoire.Check.assignView 4615706977139214064
```
