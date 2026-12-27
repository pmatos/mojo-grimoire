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

:::readable MojoGrimoire.Check.refCall MojoGrimoire.Check.checkDeref MojoGrimoire.Check.searchReceiver MojoGrimoire.Check.locating MojoGrimoire.Check.valueRooted MojoGrimoire.Check.heldLiteralMoves
*Rule: the result of a call used as a place.* A function or method
returning a reference supplies the location accessed by a following
field, subscript or method. A successful search with `List.index`
supplies a fresh integer location. Any other call, a quoted literal and
the result of an operator give a value, held in a temporary whose members
are places: used as a receiver, the call is checked whole, so its own
errors, of its callee, its arguments and their types, come before the
access: `Point(1, 2, 3).x` gives `noMatchingInit`. A list literal is
held so too, and what it moves in is uninitialized from then on: after `[x^][0].n`, `x` cannot be read. A place whose root is
such a value is a part of a temporary. Releases around a call
preserve the result's location. Locating the result leaves the read of
its value to the use that needs it. A call that borrows an element
after a list grows gets a fresh reference to that element. References
invalidated by that growth remain invalid. A pointer that a call returns is
fresh in the same way: a change that the call itself makes leaves it valid.
:::

```pins
MojoGrimoire.Check.valueRooted 5822520439915743322

MojoGrimoire.Check.testMisfit 12776749301438590146

MojoGrimoire.Check.refCall 11132019896528065060

MojoGrimoire.Check.checkDeref 7389967247429729765

MojoGrimoire.Check.searchReceiver 2878623148002339629

MojoGrimoire.Check.locating 18322064414504817508

MojoGrimoire.Check.heldLiteralMoves 3978471169364195255
```
