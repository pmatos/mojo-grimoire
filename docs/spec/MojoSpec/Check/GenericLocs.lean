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
element that `resize` takes as a parameter of the list's generic element
type.

:::readable MojoGrimoire.Check.resizesByValue MojoGrimoire.Check.fillLoc MojoGrimoire.Check.genericLocs MojoGrimoire.Check.methodLocs
*Definition: the locations of a method's arguments.* The arguments of a
method call pass the locations that located operands pass. A place passed
as the element of `resize`, of a list whose elements are used by value,
or a call that returns a reference into one, passes its location too,
as a `read` argument. Its parameter has the list's generic element type,
which is passed by reference whatever type it stands for. The same
exclusivity rule applies to the origins of a returned reference.
So `xs.resize(3, xs[0])` passes `xs[0]` beside the list it changes, and
is rejected as two arguments that alias, where `xs.resize(3, xs[0] + 0)`
is not.
:::

```pins
MojoGrimoire.Check.fillLoc 11650610231899751130

MojoGrimoire.Check.resizesByValue 8264054279501079258

MojoGrimoire.Check.methodLocs 15034028839709079656

MojoGrimoire.Check.genericLocs 14171197208119026703

```
