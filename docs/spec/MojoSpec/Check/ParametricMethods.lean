import VersoManual
import MojoGrimoire.Check.ParametricMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods of the library with parameters of their own" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.parametricMethods
*Definition: a method with parameters of its own.* These methods of the generic types take parameters beside those of their type, some of
which are not written, such as the place of the receiver. A statement may name such a method and discard it. A variable cannot keep it, which is
`arityMismatch`.
:::

```pins
MojoGrimoire.Check.parametricMethods 18290207742914529780
```
