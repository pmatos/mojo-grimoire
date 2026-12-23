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
MojoGrimoire.Parse.givesPointers 16210204480566876322

MojoGrimoire.Parse.TyEnv.madePlace 12941961966758413015

MojoGrimoire.Parse.TyEnv.pointedValues 8924796725386647836

MojoGrimoire.Parse.TyEnv.pointsToValue 14076220055879568775

MojoGrimoire.Parse.keptPlace 11683237471523336782

MojoGrimoire.Parse.keptTy 11312744150730369686

MojoGrimoire.Parse.readingValue 2755610927638516556
```
