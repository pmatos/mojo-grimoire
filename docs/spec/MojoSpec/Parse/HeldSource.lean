import VersoManual
import MojoGrimoire.Parse.HeldSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of the library that hold views or pointers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sourceMark MojoGrimoire.Parse.markedDecl MojoGrimoire.Parse.holdingSource
*Definition: a type of the library that holds views.* `Set[StringSpan[origin_of(s)]]`, `Dict[Int, Span[Int, origin_of(xs)]]` and the
other types that the library writes as structs have an origin parameter for each origin that the types of what they hold name. Their fields and methods
are those of the same type with any other elements.
:::

```pins
MojoGrimoire.Parse.sourceMark 17264876461664121141

MojoGrimoire.Parse.markedDecl 17092349147317284253

MojoGrimoire.Parse.holdingSource 4812028791203974465
```
