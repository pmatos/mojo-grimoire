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

:::readable MojoGrimoire.Parse.openMember
*Definition: a member inside braces.* In `{x=.c}` with no type expected of the braces, `.c` fits the
parameter of any initializer. What is wrong with the braces comes first.
:::

```pins

MojoGrimoire.Parse.bracesWithNames 15684023580519653065

MojoGrimoire.Parse.bracesText 2397465539494463221

MojoGrimoire.Parse.bracesNames? 4945147215655881108

MojoGrimoire.Parse.isUntypedBraces 8886556597454124384

MojoGrimoire.Parse.initFormals 16351742917392233516

MojoGrimoire.Parse.takesValue 13922953961692311477

MojoGrimoire.Parse.openMember 16939282042604778570
```
