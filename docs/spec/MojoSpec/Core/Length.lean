import VersoManual
import MojoGrimoire.Core.Length
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a number of lanes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.lengthTy MojoGrimoire.Core.lengthField MojoGrimoire.Core.lengthToInt MojoGrimoire.Core.isLibraryLength MojoGrimoire.Core.lengthOperators
*Definition: the operators of a `SIMDLength`.* Two values of the type have `+`,
`-`, `*`, `//`, `/`, `**`, `&` and `>>`, which give another one, and the six
comparisons. They have no `%`, `<<`, `|` and `^`. A program that declares a
struct with this name has that one alone.
:::

```pins
```
