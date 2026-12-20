import VersoManual
import MojoGrimoire.Check.RefCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.RefCall`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Calls that supply locations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.testMisfit
*Rule: a test that is no reference.* `not`, `and` and `or` give no
reference, but their operands are typed first, from left to right: an
operand, at any depth
of them, that is a call or a method call whose callee's signature fails
to resolve, or whose `__bool__` has an error in its signature, such as
another number of operands than one, is that error, before the binding
is no reference. So is a call or a method call that two overloads fit
equally well, which is $`\mathsf{ambiguousCall}`.
:::

:::readable MojoGrimoire.Check.refCall MojoGrimoire.Check.checkDeref MojoGrimoire.Check.searchReceiver MojoGrimoire.Check.locating
*Rule: the result of a call used as a place.* A function or method
returning a reference supplies the location accessed by a following
field, subscript or method. A successful search with `List.index`
supplies a fresh integer location. A quoted literal and the result of an
operator are values: used as a receiver, they are checked whole. Any
other call is no place,
$`\mathsf{notAReference}`, but the call is checked whole first, so its
own errors, of its callee, its arguments and their types, come before
the access: `Point(1).x` gives `noMatchingInit`. Releases around a call
preserve the result's location. Locating the result leaves the read of
its value to the use that needs it. A call that borrows an element
after a list grows gets a fresh reference to that element. References
invalidated by that growth remain invalid.
:::

```pins
MojoGrimoire.Check.testMisfit 13026435181961070763

MojoGrimoire.Check.refCall 3690434796082920055

MojoGrimoire.Check.checkDeref 13458469306448759783

MojoGrimoire.Check.searchReceiver 12812950829501290049

MojoGrimoire.Check.locating 5055688055861026539
```
