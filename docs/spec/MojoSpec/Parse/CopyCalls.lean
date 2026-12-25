import VersoManual
import MojoGrimoire.Parse.CopyCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.CopyCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Copies and moves by keyword: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.copyOrMove MojoGrimoire.Parse.literalOf MojoGrimoire.Parse.seenMoving
*Rule: `T(copy=x)` and `T(move=x)`.* `T(copy=x)` gives the value of $`x`, whose
type is `T` and can be copied, and `T(move=x^)` that of $`x`, which ends it.
`T(move=x)` gives $`x` by value, which needs a type that can be copied
implicitly. Any other value of the type `T` may stand for $`x`, and so may a literal
that converts to `T`, as in `Int(copy=3)`. No other argument has a matching
constructor.

`T(copy=x)` takes its value as an argument by value does: the last use of $`x` moves it,
and an earlier one copies it. The transfer in `T(copy=x^)` ends nothing, and $`x` may be
used again. For a struct, a list or an array, whose moves can be seen,
both expressions are calls of a function (`copyMaker`).
:::

:::readable MojoGrimoire.Parse.TyEnv.libraryCopy MojoGrimoire.Parse.writtenType? MojoGrimoire.Parse.ofBareType MojoGrimoire.Parse.bareTable
*Rule: the types of the standard library.* They have these constructors too:
`Int(copy=n)`, `List[Int](copy=xs)`. The arguments of `List`, `Array`, `Optional`,
`Tuple`, `Dict` and `Span` may be left out, and the value gives them: `List(copy=xs)`.
`Dict(…)` with any other arguments, or with none, is `noMatchingInit`. A
name that the program declares is not the library's.
:::

```pins

MojoGrimoire.Parse.TyEnv.copyOrMove 8231284275801283508

MojoGrimoire.Parse.literalOf 1126082835851476513

MojoGrimoire.Parse.TyEnv.libraryCopy 15848903889297263186

MojoGrimoire.Parse.writtenType? 10782392706475893913

MojoGrimoire.Parse.ofBareType 8819696726588542391

MojoGrimoire.Parse.unmoved 15509610509155120455
MojoGrimoire.Parse.bareTable 8269324066515748439
MojoGrimoire.Parse.seenMoving 11756554451301767215
```
