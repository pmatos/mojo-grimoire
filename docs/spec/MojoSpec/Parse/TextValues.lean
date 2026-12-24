import VersoManual
import MojoGrimoire.Parse.TextValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "One type of texts as another" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.textTy MojoGrimoire.Parse.viewsText MojoGrimoire.Parse.textOf MojoGrimoire.Parse.staticOf MojoGrimoire.Parse.wholeTextOf
*Definition: the types of texts.* They are `String`, the type of a literal, `StringSpan`
and `StaticString`.
:::

:::readable MojoGrimoire.Parse.givenText MojoGrimoire.Parse.viewedPieces
*Rule: conversions between texts.* Where a `StringSpan` is expected, any text fits: a
view of all of it is taken. Where a `StaticString` is expected, a literal
fits, and nothing else. Where a `String` is expected, a literal or a `StaticString`
fits, and a `StringSpan` does not: `String(v)` makes the copy.
The parts of a literal become a list of views where that is expected.
:::

```pins

MojoGrimoire.Parse.textTy 11355158797894466474

MojoGrimoire.Parse.viewsText 12103143088204517828

MojoGrimoire.Parse.textOf 14726182148871633247

MojoGrimoire.Parse.staticOf 11601159756622008025

MojoGrimoire.Parse.wholeTextOf 6141199918967657381

MojoGrimoire.Parse.givenText 843146966428928344

MojoGrimoire.Parse.viewedPieces 9962990323543936606
```
