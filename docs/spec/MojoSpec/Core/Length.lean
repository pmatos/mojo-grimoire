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
MojoGrimoire.Core.lengthTy 15525357633319312688

MojoGrimoire.Core.lengthField 6244583458325208627

MojoGrimoire.Core.lengthToInt 5284291106944505836

MojoGrimoire.Core.isLibraryLength 2682338800082982315

MojoGrimoire.Core.lengthOperators 920518273203144670
```
