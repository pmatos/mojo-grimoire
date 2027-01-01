import VersoManual
import MojoGrimoire.Parse.MethodReferences
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A method named without a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.soundOwner MojoGrimoire.Parse.isLibraryPath MojoGrimoire.Parse.methodsOf MojoGrimoire.Parse.InferredPlace.value
*Rule: a method of a value without its call.* When `v` has a value and `m` is a method of
its type, `v.m` alone is an error, and the place where it stands says which. As an
argument it is one that does not fit. Elsewhere it is an `unsupportedBoundMethod` when `v`
has one method $`m`, and an `ambiguousCall` when it has several. An error in $`v` itself
comes first. A path of the library has one method `parts`. An index that is the value of a dictionary's entry, where a
loop gives the entry, has the type of the variable of a loop over indices.
:::

```pins
MojoGrimoire.Parse.soundOwner 13320965451687475662

MojoGrimoire.Parse.isLibraryPath 2898717270674640010

MojoGrimoire.Parse.methodsOf 13347307031234967481

MojoGrimoire.Parse.InferredPlace.value 7651065529065067235
```
