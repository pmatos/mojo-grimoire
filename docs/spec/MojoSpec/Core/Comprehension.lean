import VersoManual
import MojoGrimoire.Core.Comprehension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names for comprehensions" =>

:::moduleDocs
:::

A comprehension such as `[e for x in xs if c]` has *clauses*, each a `for` or an
`if`, and an *element* `e`, or a key and a value. No program can spell the names of
this section.

:::readable MojoGrimoire.Core.compCall MojoGrimoire.Core.whenCall MojoGrimoire.Core.elementCall MojoGrimoire.Core.memberCall MojoGrimoire.Core.pairCall
*Definition: the comprehension as a call.* `[e for x in xs if c]` is
`$comp(for(x, xs, $when(c, $each(e))))`, where `for` stands for the call
that begins a `for` loop which binds its target in the same way. A set
comprehension ends in `$member(e)` and a dictionary comprehension in `$pair(k, v)`.
The loops and tests that a comprehension abbreviates replace it once the types are
known.
:::

:::readable MojoGrimoire.Core.compMethod
*Definition: the method of a comprehension.* Each round gives its element to
`append` in a list comprehension and to `add` in a set comprehension, and its
key and value to `__setitem__` in a dictionary comprehension.
:::

```pins
MojoGrimoire.Core.compCall 16042302948780062149

MojoGrimoire.Core.whenCall 11892127176493337294

MojoGrimoire.Core.elementCall 14150324634011455772

MojoGrimoire.Core.memberCall 8955976637008806726

MojoGrimoire.Core.pairCall 9363338566549039915

MojoGrimoire.Core.compMethod 5483914985833355031
```
