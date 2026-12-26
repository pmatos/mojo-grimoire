import VersoManual
import MojoGrimoire.Parse.TextIters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of an iterator over a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.textIterator?
*Rule: making an iterator.* `s.codepoints()` holds a view of $`s`, so its type names the origin of what `s` holds, and a
change of `s` makes the iterator invalid. That of a literal or of a `StaticString` holds a
`StaticString` and gives such parts. A literal has no `bytes` and no `grapheme_indices`.
:::

:::readable MojoGrimoire.Parse.textWalked? MojoGrimoire.Parse.iterPieces MojoGrimoire.Parse.walkedArgs
*Rule: walking an iterator that no variable holds.* A loop over `s.codepoints()` and `List(s.codepoints())` visit the
parts of the text in order, as they do for an iterator in a variable. All the parts are found at the start.
:::

:::readable MojoGrimoire.Parse.iterFunction
*Rule: `List` and `iter`.* `List(it)` is the list of the parts, and `List[T](it)` needs parts of the type $`T`.
`iter(s)` of a text has no matching form.
:::

```pins

MojoGrimoire.Parse.TyEnv.textIterator? 8542497540327570423

MojoGrimoire.Parse.textWalked? 11290058894052268038

MojoGrimoire.Parse.iterPieces 861620970367143710

MojoGrimoire.Parse.walkedArgs 249207742767620373

MojoGrimoire.Parse.iterFunction 8036521998011303120
```
