import VersoManual
import MojoGrimoire.Parse.LiteralViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.LiteralViews` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Literals where a view is expected: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.listsElems MojoGrimoire.Parse.showable
*Rule: what a literal shows in a view.* Each element must fit the type that the
view shows (`showable`): it has that type, once an integer or a floating-point
literal has taken a number type, or it is a quoted literal where a `String` is
shown. Where a list is shown, a literal makes one when its own elements have the
type of the list's elements, or are literals that take it (`listsElems`): in
`f([[1], [2]])` for `s: Span[List[Float64], _]` both lists hold a `Float64`. A
variable does not convert there: `f([[x]])` with $`x` an $`\mathsf{Int}` is
`typeMismatch`. Where a struct is shown, the element has that type by itself, so
`[1, None]` shows no optional values.
:::

:::readable MojoGrimoire.Parse.sameLengths MojoGrimoire.Parse.oneType
*Rule: literals in a literal.* The elements of a literal first get one type
together, in which a literal is an array. So the literals in a literal must have
the same lengths, at every depth: `f([[1, 2], [3]])` is `typeMismatch`. After a
first element that is a list, a literal of any length, the empty one too, becomes
a list like it, as in `f([xs^, [], [2, 3]])`. A list after a literal is
`typeMismatch`.
:::

:::readable MojoGrimoire.Parse.viewedLiteralName MojoGrimoire.Parse.viewOfLiteral
*Definition: the view of a literal.* A literal where a view is expected stands for
the slice of all of it, until the call that takes it is known.
:::

```pins

MojoGrimoire.Parse.listsElems 9399998503379122327

MojoGrimoire.Parse.showable 11791840984412135660

MojoGrimoire.Parse.sameLengths 1648603627216665941

MojoGrimoire.Parse.oneType 8548644316469174131

MojoGrimoire.Parse.viewedLiteralName 13416570150745529341

MojoGrimoire.Parse.viewOfLiteral 16487794457222331534
```
