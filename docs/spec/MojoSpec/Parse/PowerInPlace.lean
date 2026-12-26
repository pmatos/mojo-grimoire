import VersoManual
import MojoGrimoire.Parse.PowerInPlace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.PowerInPlace` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The exponent as it is typed: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.heldExponent MojoGrimoire.Parse.powerInPlace MojoGrimoire.Parse.exponentOf
*Rule: a literal as the exponent of `**=`.* An integer literal is an `Int`, and so is
a list with one. A float literal does not become one: `x **= 1.5` is
`violatedConstraint`, which is an error of the running program's functions, so it comes after
the errors of types and not at all in a function that nothing calls. An
exponent that has another type is a `typeMismatch`. The rule holds for an element or a field
as it does for a variable.
:::

```pins
MojoGrimoire.Parse.heldExponent 901618701269685111

MojoGrimoire.Parse.powerInPlace 2308571251954989220

MojoGrimoire.Parse.exponentOf 9155612122798172384
```
