import VersoManual
import MojoGrimoire.Parse.OriginValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.OriginValues` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Expressions in an origin: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placePart? MojoGrimoire.Parse.valueParts MojoGrimoire.Parse.writtenOut MojoGrimoire.Parse.writtenOrigin
*Rule: an expression in an origin.* In `ref [o] T`, and in the `origin_of(…)` of it, a place may
stand in parentheses, `ref [(x)] T`, and its index may be any expression:
`ref [xs[i]] T` names every element of $`xs`. An expression that is no place, such as
`3`, `x + 1` or `f(x)`, has no place in memory, so it is `escapingReference`, unless it
uses a name that nothing has, which is `unknownVariable`. The same holds of a literal in
`origin_of(3)`, and of a type with its arguments, `ref [List[T]] T`.
:::

:::readable MojoGrimoire.Parse.writtenWords MojoGrimoire.Parse.writtenText
*Definition: the names and the text of a written value.* The names are those of variables,
functions and types in its text, from left to right. A member after a `.` is not
among them, since it has a meaning only for the value before it, and neither is the
name of a parameter before a `=`.
:::

```pins
MojoGrimoire.Parse.placePart? 12160638648391541043

MojoGrimoire.Parse.valueParts 14674823379339307862

MojoGrimoire.Parse.writtenWords 1635096772105755553

MojoGrimoire.Parse.writtenText 11807448549352732370

MojoGrimoire.Parse.writtenOrigin 9471197067404102436

MojoGrimoire.Parse.writtenOut 3979462747745775643
```
