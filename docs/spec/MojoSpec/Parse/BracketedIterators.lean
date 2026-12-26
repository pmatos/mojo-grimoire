import VersoManual
import MojoGrimoire.Parse.BracketedIterators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterator functions with brackets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.reversedBraces? MojoGrimoire.Parse.bracketedIterator?
*Rule: `reversed({…})`, and brackets.* Elements in braces are no set for `reversed` but a sequence, so one that stands there twice is given twice.
`reversed[T](xs)` is `reversed(xs)` when `xs` is a list or an array of elements of the type `T`, such elements in braces, or a
dictionary with such keys. A literal `[…]` of them may be a list or an array, which is `ambiguousCall`, and any other argument is `noMatchingInit`.
`enumerate`, `zip` and the other iterator functions have no parameters in brackets: `map[f](xs)` is `noMatchingInit`.
:::

```pins
MojoGrimoire.Parse.reversedBraces? 4189059839533715164

MojoGrimoire.Parse.bracketedIterator? 13389440399789872374
```
