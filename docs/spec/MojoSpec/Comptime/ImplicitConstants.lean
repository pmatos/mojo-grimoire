import VersoManual
import MojoGrimoire.Comptime.ImplicitConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants that a use copies: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.explicitGenerics MojoGrimoire.Comptime.madeImplicitly
*Definition: constants made by their use.* A value of a constant is made wherever the
constant is used when its type is copied implicitly. That leaves out a list, an array, a
dictionary, a set, a struct of the program that is not copied implicitly, and a variant
or an Optional that holds a value of one of these types.
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 2075143055072438550

MojoGrimoire.Comptime.explicitGenerics 13935482869527634492
```
