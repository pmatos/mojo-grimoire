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

:::readable MojoGrimoire.Parse.TyEnv.copyOrMove MojoGrimoire.Parse.literalOf
*Rule: `T(copy=x)` and `T(move=x)`.* `T(copy=x)` is a copy of the place `x`, whose
type is `T` and can be copied. `T(move=x^)` is the transfer of `x`, and
`T(move=x)` gives `x` by value, which needs a type that can be copied
implicitly. Any other value of the type `T` is itself the new value. A literal
is one of the type `T` when it converts to it, as in `Int(copy=3)`. No other
argument has a matching constructor.
:::

:::readable MojoGrimoire.Parse.TyEnv.libraryCopy MojoGrimoire.Parse.writtenType? MojoGrimoire.Parse.ofBareType MojoGrimoire.Parse.bareTable
*Rule: the types of the standard library.* They have these constructors too:
`Int(copy=n)`, `List[Int](copy=xs)`. The arguments of `List`, `Array`, `Optional`,
`Tuple`, `Dict` and `Span` may be left out, and the value gives them: `List(copy=xs)`.
`Dict(…)` with any other arguments, or with none, is `noMatchingInit`. A
name that the program declares is not the library's.
:::

:::readable MojoGrimoire.Parse.unmoved
*Rule: a value that no variable held.* `T(copy=f())` moves the result of `f` once
more into a variable that takes it. Anywhere else it is the result itself.
:::

```pins

MojoGrimoire.Parse.TyEnv.copyOrMove 1427534535505076618

MojoGrimoire.Parse.literalOf 1126082835851476513

MojoGrimoire.Parse.TyEnv.libraryCopy 15848903889297263186

MojoGrimoire.Parse.writtenType? 10782392706475893913

MojoGrimoire.Parse.ofBareType 8819696726588542391

MojoGrimoire.Parse.unmoved 15509610509155120455

MojoGrimoire.Parse.bareTable 8269324066515748439
```
