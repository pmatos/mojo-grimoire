import VersoManual
import MojoGrimoire.Check.CaseRoom
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.CaseRoom`
(ADR-2026-11-15-2030). Each block explains declarations of that module and pins
their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Room beside a case: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.requireNoRoom
*Rule: which case an aligned value has.* A value of an `enum` with `@align(16)`
has room beside its case. A `match` or a comparison that asks which case it has
is a `violatedConstraint` in every function that is instantiated. A program that
only makes such a value and passes it on is valid.
:::

```pins

MojoGrimoire.Check.requireNoRoom 11045261230244605204
```
