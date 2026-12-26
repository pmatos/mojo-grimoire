import VersoManual
import MojoGrimoire.Parse.NamedBraces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Braces with names" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracesWithNames MojoGrimoire.Parse.bracesText MojoGrimoire.Parse.bracesNames? MojoGrimoire.Parse.isUntypedBraces
*Rule: braces with names are a call of the expected type.* Where a `Pt` is expected,
`{x=1, y=2}` is `Pt(x=1, y=2)`:

```
var p: Pt = {x=1, y=2}
var line: Line = {start={x=0, y=0}, end=p}
draw({y=3, x=4})
```

What they hold runs in the order of the text. An initializer that lacks one of the
names, a name given twice, and a value without a name after one with a name
are `noMatchingInit`. Where no type is expected the values are read, and
then the braces are an `invalidType`.
:::

:::readable MojoGrimoire.Parse.initFormals MojoGrimoire.Parse.takesValue
*Rule: braces choose a declaration.* Among several declarations of a function,
braces fit a parameter whose type has an initializer that takes these names with
values of these types. How well the values fit does not count, so two such
parameters make the call ambiguous.
:::

:::readable MojoGrimoire.Parse.madeOfValues
*Rule: what braces with values may be.* `{a, b}` may be a set of values that convert to its elements, `{a}` and `{}` a number, a
`Bool` or an `Optional`, and `{}` also an empty list or dictionary. Each of these is a candidate where a call
chooses among several declarations.
:::

```pins
MojoGrimoire.Parse.bracesWithNames 3734029459682057575

MojoGrimoire.Parse.bracesText 2397465539494463221

MojoGrimoire.Parse.bracesNames? 7655942330030859084

MojoGrimoire.Parse.isUntypedBraces 8886556597454124384

MojoGrimoire.Parse.initFormals 3569995248641248996

MojoGrimoire.Parse.takesValue 9061098833926296823

MojoGrimoire.Parse.madeOfValues 12920618838615283979
```
