import VersoManual
import MojoGrimoire.Parse.ArrayCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.ArrayCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls that make an array of an array: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.repeatLine MojoGrimoire.Parse.bracketsLine MojoGrimoire.Parse.worksOut MojoGrimoire.Parse.worksOutArgument
*Definition: types that need a number worked out.* A program is read as one with compile-time code from the first of
these on: a call of `repeat` with brackets, an `Index` with the type of its numbers, a type of the library
whose brackets have a number below zero, a text or a `Bool` where it takes a number, an `IndexList` with the type of its numbers by position,
and the initializer of a `StaticTuple` by its name.
:::

:::readable MojoGrimoire.Parse.TyEnv.arrayMethodCall
*Rule: the results of `repeat` and `concat`.* `a^.repeat[k]()` has $`k` times the elements of $`a`, whose type must be
copyable. Without brackets it lacks its number. `a^.concat(b^)` takes an array of the same element type, and its type has the sum of
both lengths. Both end $`a`.
:::

```pins
MojoGrimoire.Parse.repeatLine 16362302050989401009

MojoGrimoire.Parse.bracketsLine 11575536953421133490

MojoGrimoire.Parse.worksOut 482098852035188439

MojoGrimoire.Parse.worksOutArgument 18159992633985493992

MojoGrimoire.Parse.TyEnv.arrayMethodCall 18309537730630787038
```
