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

:::readable MojoGrimoire.Parse.givesPointers MojoGrimoire.Parse.TyEnv.madePart? MojoGrimoire.Parse.TyEnv.madePlace MojoGrimoire.Parse.TyEnv.madeLate MojoGrimoire.Parse.TyEnv.pointedValues MojoGrimoire.Parse.TyEnv.pointsToValue
*Definition: values that a pointer may outlast.* These are the arguments that
no variable holds and that the origin of the result names. An argument passed
to a `var` parameter is none of them, since the call takes it over.
A subscript of a struct whose getter gives a value, as in `f(h[4])`, is such an
argument, and so is a part of it, as `h[4].w`. When the getter gives a
reference, `h[4]` is a part of `h`, and the pointer points into `h`.
:::

:::readable MojoGrimoire.Parse.keptPointer MojoGrimoire.Parse.keptTy
*Rule: a hidden variable for the value.* A hidden variable, declared before the
statement, holds such a value. It is destroyed after the last use of the
pointer. The arguments to its left are evaluated before it.
A pointer made to such a value, as in `Pointer(to=T(1))` or `Pointer(to=h[4])`, can only read it.
:::

:::readable MojoGrimoire.Parse.readingValue
*Rule: only reading.* Through a pointer to a `ref` parameter, a value that no
variable holds can only be read.
:::

```pins
MojoGrimoire.Parse.givesPointers 16210204480566876322

MojoGrimoire.Parse.TyEnv.madePart? 12203537413224613826

MojoGrimoire.Parse.TyEnv.madeLate 15934186317332432902

MojoGrimoire.Parse.TyEnv.madePlace 17601480462341892522

MojoGrimoire.Parse.TyEnv.pointedValues 3518290037969039835

MojoGrimoire.Parse.TyEnv.pointsToValue 171037313182343061

MojoGrimoire.Parse.keptPointer 2808789995957390828

MojoGrimoire.Parse.keptTy 11312744150730369686

MojoGrimoire.Parse.readingValue 2755610927638516556
```
