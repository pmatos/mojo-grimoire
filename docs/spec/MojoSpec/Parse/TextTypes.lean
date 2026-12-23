import VersoManual
import MojoGrimoire.Parse.TextTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The struct of a static text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.staticSource MojoGrimoire.Parse.staticDecl
*Definition: `StaticString`.* A `StaticString` is a value that can be copied without
being asked for, compared, hashed and written. A write gives its text.
:::

```pins
MojoGrimoire.Parse.staticSource 7629842428202584969

MojoGrimoire.Parse.staticDecl 16688951777459488098
```
