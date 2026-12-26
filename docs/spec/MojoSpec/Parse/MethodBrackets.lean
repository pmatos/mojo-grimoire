import VersoManual
import MojoGrimoire.Parse.MethodBrackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Brackets after a method" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracketedMethod?
*Rule: brackets after a method or a field.* A method that declares no parameters in brackets takes none: `s.upper[0]()` is an `arityMismatch`,
and `noMatchingMethod` when the method has several declarations.
After a field they are a subscript, so `f.xs[]()` asks the list `f.xs` for an element with no index, which is `noMatchingMethod`.
:::

```pins
MojoGrimoire.Parse.bracketedMethod? 5804966818873702100
```
