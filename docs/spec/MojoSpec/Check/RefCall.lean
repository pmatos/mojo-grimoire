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

:::readable MojoGrimoire.Check.refCall MojoGrimoire.Check.checkDeref MojoGrimoire.Check.searchReceiver
*Rule: the result of a call used as a place.* A function or method
returning a reference supplies the location accessed by a following
field, subscript or method. A successful search with `List.index`
supplies a fresh integer location. A failure to resolve the call or
a wrong number of arguments is reported before the access. The same
holds for malformed range and iterator calls. Releases around a call
preserve the result's location.
:::

```pins
MojoGrimoire.Check.testMisfit 13026435181961070763

MojoGrimoire.Check.refCall 3690434796082920055

MojoGrimoire.Check.checkDeref 2499155387259929540

MojoGrimoire.Check.searchReceiver 3874630834903207840
```
