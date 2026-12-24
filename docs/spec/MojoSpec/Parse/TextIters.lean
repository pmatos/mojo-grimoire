import VersoManual
import MojoGrimoire.Parse.TextIters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of an iterator over a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iterPieces MojoGrimoire.Parse.walkedArgs
*Rule: walking an iterator.* A loop, `List`, `enumerate` and `zip` walk the parts that the
iterator still gives. They walk a copy, so the iterator stays where it was.
:::

:::readable MojoGrimoire.Parse.iterFunction
*Rule: `len`, `next`, `iter`, `List` and `Bool`.* `len(it)` and `next(it)` are the methods
`__len__` and `__next__`, and `iter(it)` is `it`. `List(it)` is the list of the parts, and
`List[T](it)` needs parts of the type $`T`. `Bool(it)` and `iter(s)` of a text have no
matching form.
:::

```pins

MojoGrimoire.Parse.iterPieces 2113331946017425263

MojoGrimoire.Parse.walkedArgs 4963517642117116331

MojoGrimoire.Parse.iterFunction 516674078620330205
```
