import VersoManual
import MojoGrimoire.Parse.PointerTemps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that a returned pointer may point to" =>

:::moduleDocs
:::

A function can return a pointer to its argument. When the caller passes a value
that no variable holds, that value lives as long as the pointer is used.

:::readable MojoGrimoire.Parse.givesPointers MojoGrimoire.Parse.TyEnv.madePlace MojoGrimoire.Parse.TyEnv.pointedValues MojoGrimoire.Parse.TyEnv.pointsToValue
*Definition: values that a pointer may outlast.* These are the arguments that
no variable holds and that the origin of the result names. An argument passed
to a `var` parameter is none of them, since the call takes it over.
:::

:::readable MojoGrimoire.Parse.keptPlace MojoGrimoire.Parse.keptTy
*Rule: a hidden variable for the value.* A hidden variable, declared before the
statement, holds such a value. It is destroyed after the last use of the
pointer. The arguments to its left are evaluated before it.
:::

:::readable MojoGrimoire.Parse.readingValue
*Rule: only reading.* Through a pointer to a `ref` parameter, a value that no
variable holds can only be read.
:::

```pins
MojoGrimoire.Parse.givesPointers 0

MojoGrimoire.Parse.TyEnv.madePlace 0

MojoGrimoire.Parse.TyEnv.pointedValues 0

MojoGrimoire.Parse.TyEnv.pointsToValue 0

MojoGrimoire.Parse.keptPlace 0

MojoGrimoire.Parse.keptTy 0

MojoGrimoire.Parse.readingValue 0
```
