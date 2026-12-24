import VersoManual
import MojoGrimoire.Parse.OutsideKeywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.OutsideKeywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Keywords outside the subset: readable blocks" =>

:::moduleDocs
:::

Some uses of keywords and markers, and some calls of C functions, are not
specified yet.

:::readable MojoGrimoire.Parse.outsideKeyword
*Rule: the standard library.* An argument given to a function or a method of
the standard library by a keyword that the subset does not bind to one of its
parameters is outside the subset.
:::

:::readable MojoGrimoire.Parse.functionValueOutside MojoGrimoire.Parse.turnsOutside
*Rule: function values.* A function with a default value other than an
integer or a Boolean literal, used as a value, is outside the subset, and so is a call of a
function value whose arguments have effects and stand in another order than
that of the parameters.
:::

:::readable MojoGrimoire.Parse.foreignOutside MojoGrimoire.Parse.resultUnused
*Limit: calls of C functions.* A call of a C function is outside the subset
when it passes or takes a value whose kinds are not specified. So is a use of a
result of the type `NoneType`. A statement that calls the function for nothing
is no use of it.
:::

:::readable MojoGrimoire.Parse.indicesOutside
*Limit: several indices.* A subscript with several indices or a keyword is not
covered where a member of it is used or a `mut` parameter takes it, if its keywords
have effects in another order than that of the parameters.
:::

```pins
MojoGrimoire.Parse.outsideKeyword 8959849993281521316

MojoGrimoire.Parse.functionValueOutside 839045195643722116

MojoGrimoire.Parse.turnsOutside 16684007284834167248

MojoGrimoire.Parse.indicesOutside 14397153796154368182

MojoGrimoire.Parse.foreignOutside 14648047046722609099

MojoGrimoire.Parse.resultUnused 14011089129997185233
```
