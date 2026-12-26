import VersoManual
import MojoGrimoire.Parse.IteratorLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over the iterators of a variable" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.walkedExpr MojoGrimoire.Parse.walksValue MojoGrimoire.Parse.TyEnv.walkedSource MojoGrimoire.Parse.TyEnv.askedSource
*Definition: what a loop walks.* The head of a loop may make an iterator of other
iterables. When one of these is an iterator that a variable holds, a collection or an `Optional`, the
loop walks the iterator as a value. Otherwise it takes the steps of the iterators itself, with
the same effects. A loop over an `Optional` walks `iter` of it, unless its value is of a type
parameter that may not be copied or destroyed (`TyEnv.openLoop`).
:::

:::readable MojoGrimoire.Parse.TyEnv.referenceLoop?
*Rule: a loop over references.* A loop over `it` walks a copy of the iterator, which leaves `it` where it was, and one
over `it^` the iterator itself. When it gives references, a plain name reads the element in its place, `for ref`
may change it if the list may change, and `for var` makes a copy.
:::

```pins

MojoGrimoire.Parse.TyEnv.walkedExpr 15808109145781908718

MojoGrimoire.Parse.walksValue 11944736071078529387

MojoGrimoire.Parse.TyEnv.walkedSource 9777193177080101954

MojoGrimoire.Parse.TyEnv.askedSource 12831632396599538188

MojoGrimoire.Parse.TyEnv.referenceLoop? 4418737975559117978
```
