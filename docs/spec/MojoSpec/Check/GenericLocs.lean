import VersoManual
import MojoGrimoire.Check.GenericLocs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.GenericLocs` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Locations passed to a generic parameter: readable blocks" =>

:::moduleDocs
:::

The locations that the arguments of a method call pass, among them the
element that `resize` or `_unchecked_grow` takes as a parameter of the list's generic element
type.

:::readable MojoGrimoire.Check.elementMisfit
*Element constraints.* Searching a list, testing array membership,
or comparing two lists or arrays of structs with `==` or `!=`
requires an element type that conforms to `Equatable`. The methods
`_unchecked_grow` and `__reversed__` need a `Copyable` element. A missing conformance
gives `violatedConstraint` once the call's arguments have matched.
The comparisons and `__contains__` of a view require `Equatable`, and its
`fill` and `copy_from` an element that can be copied.
:::

:::readable MojoGrimoire.Check.resizesByValue MojoGrimoire.Check.fillLoc MojoGrimoire.Check.genericLocs MojoGrimoire.Check.methodLocs
*Definition: the locations of a method's arguments.* The arguments of a
method call pass the locations that located operands pass. A place passed
as the fill of `resize` or `_unchecked_grow`, of a list whose elements are used by value,
or a call that returns a reference into one, passes its location too,
as a `read` argument. Its parameter has the list's generic element type,
which is passed by reference whatever type it stands for. The same
exclusivity rule applies to the origins of a returned reference.
So `xs.resize(3, xs[0])` passes `xs[0]` beside the list it changes, and
is rejected as two arguments that alias, where `xs.resize(3, xs[0] + 0)`
is not.
The value of a view's `fill` passes its location in the same way.
:::

```pins
MojoGrimoire.Check.elementMisfit 11010054402863438033

MojoGrimoire.Check.fillLoc 12195881638775610956

MojoGrimoire.Check.resizesByValue 10556474293296842416

MojoGrimoire.Check.methodLocs 5579185250942876757

MojoGrimoire.Check.genericLocs 5570636057270368680
```
