import VersoManual
import MojoGrimoire.Parse.WrittenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading what is no origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.literalOrigin? MojoGrimoire.Parse.appliedOrigin?
*Definition: a literal or a type where an origin stands.* The program is read as if the literal, or the generic type
with its arguments, were a name that no variable has. The rules for origins then reject it.
:::

:::readable MojoGrimoire.Parse.indexFields MojoGrimoire.Parse.originIndex
*Syntax: an index in an origin.* The index in `origin_of(xs[i])` is a number, a variable, or a field of one, `a.i`.
:::

```pins

MojoGrimoire.Parse.literalOrigin? 11401808064492873510

MojoGrimoire.Parse.appliedOrigin? 312582021637038881

MojoGrimoire.Parse.indexFields 3959263725141495595

MojoGrimoire.Parse.originIndex 17944709147182499413
```
