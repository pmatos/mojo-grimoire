import VersoManual
import MojoGrimoire.Parse.GenericArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.GenericArgs` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The arguments of a generic call: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.literalTy MojoGrimoire.Parse.TyEnv.literalTy.element MojoGrimoire.Parse.TyEnv.genericCall
*Rule: a list literal gives a type parameter.* In a call of a generic
function, a list literal given for a `List[P]` or an `Array[P, n]` counts as a
list or an array itself, of the type that its elements have: `f([1, 2])` gives
the $`T` of a `List[T]` the type `Int`. When $`P` is a list or an array too,
the first element, a literal, says what it holds. An empty literal gives
nothing. For any other parameter a literal has the type it has on its own, an
array. A member `.c` has the type of another argument whose parameter has the same
type, so `g(E.a, .b)` calls a `g(x: T, y: T)` with the cases of `E`. Braces with names have the type of
such an argument only when it stands before them.
:::

```pins
MojoGrimoire.Parse.TyEnv.literalTy 17075441271598770869

MojoGrimoire.Parse.TyEnv.literalTy.element 15584334451864836804

MojoGrimoire.Parse.TyEnv.genericCall 13335398805619939764
```
