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

:::readable MojoGrimoire.Parse.indexFields MojoGrimoire.Parse.originIndex MojoGrimoire.Parse.indexParts MojoGrimoire.Parse.argumentPart MojoGrimoire.Parse.indexOperators MojoGrimoire.Parse.indexJoins MojoGrimoire.Parse.indexFunctions
*Syntax: an index in an origin.* The index in `origin_of(xs[i])` is made of numbers and operators between them. A
number is a literal, a variable, a field `a.i`, an element `ys[j]`, or a call of a function of the program or of `len`,
`abs`, `min`, `max` or `Int`. A conditional value `a if c else b` has two of them, and any test `c`. A comparison, `and`, `or`
and a comma give a value that is no number. A slice and a call of a method are outside the subset there.
:::

```pins

MojoGrimoire.Parse.literalOrigin? 11401808064492873510

MojoGrimoire.Parse.appliedOrigin? 312582021637038881

MojoGrimoire.Parse.indexFields 3959263725141495595

MojoGrimoire.Parse.originIndex 7376531700763295265

MojoGrimoire.Parse.indexParts 12474293174654829822

MojoGrimoire.Parse.argumentPart 18181460597610002969

MojoGrimoire.Parse.indexOperators 4946927256259408086

MojoGrimoire.Parse.indexJoins 591017315598411549

MojoGrimoire.Parse.indexFunctions 13638785177821511981
```
