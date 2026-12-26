import VersoManual
import MojoGrimoire.Parse.ComprehensionPlace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A comprehension given to a place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Filling MojoGrimoire.Parse.BodyScope.filling? MojoGrimoire.Parse.BodyScope.fill
*Rule: a comprehension fills its place.* `p = [e for x in xs]` is
`p = List[T]()` and then `for x in xs: p.append(e)`. `var p = …` and `ref p = …` do the
same with a new variable, and so do a set with `add` and a dictionary with
`__setitem__`. It follows that

* the indices in $`p` are evaluated once, before the first iterable;
* the old value of $`p` is destroyed before the first iterable is evaluated;
* the comprehension reads $`p` as filled so far: after `xs = [1, 2]`, the
  statement `xs = [x + 1 for x in xs]` leaves `xs` empty;
* an error raised in a round leaves in $`p` the elements of the rounds before;
* $`p` may be a variable without a value, and may not be one that cannot change.

Everywhere else the comprehension fills a hidden variable, whose value is then used:
as an argument, an operand, a part of a literal, the value of `return` or of `_ =`, an arm of a
conditional, and where a setter writes the place assigned to. A variable whose type is written without its
parameters, `var xs: List = [e for x in xs]`, is an error of its own.
:::

```pins
MojoGrimoire.Parse.Filling 1462348556124503327

MojoGrimoire.Parse.BodyScope.filling? 9170544785207021425

MojoGrimoire.Parse.BodyScope.fill 15089831267034339750
```
