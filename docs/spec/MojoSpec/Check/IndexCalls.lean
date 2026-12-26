import VersoManual
import MojoGrimoire.Check.IndexCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls in the index of an origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.IndexScope
*Definition: the variables that an index may read.* Those in scope where the origin stands, each with its type and with
whether the program may change it there.
:::

:::readable MojoGrimoire.Check.IndexValue MojoGrimoire.Check.noIndexValue MojoGrimoire.Check.numeric MojoGrimoire.Check.shownNumbers MojoGrimoire.Check.fitsType MojoGrimoire.Check.joinedType MojoGrimoire.Check.countedElem
*Rule: literals and elements in an index.* A literal number, and an operation on literals alone, has no type of its own
and converts to any type of number. In a list or in `a if c else b` it takes the type of the values beside it, and two
values of different types are `typeMismatch`.
:::

:::readable MojoGrimoire.Check.calledType MojoGrimoire.Check.calledForm MojoGrimoire.Check.IndexForm MojoGrimoire.Check.IndexForm.misfit MojoGrimoire.Check.declaredForm MojoGrimoire.Check.methodType MojoGrimoire.Check.namedMethodType MojoGrimoire.Check.methodForms
*Rule: calls in an index.* The arguments of a call fill the parameters as in any call. One that is missing or left over is
`arityMismatch`, one of another type `typeMismatch`, and one that may not be changed is `immutablePlace` for a `mut`
parameter. When a method has several declarations and none fits, the error is `noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.namesNoPlace
*Definition: names without a place.* A literal, a type and a function have no place, so they are no origin.
:::

```pins
MojoGrimoire.Check.IndexScope 3327586139265865545

MojoGrimoire.Check.namesNoPlace 15903649225318924030

MojoGrimoire.Check.IndexValue 9159906619864420907

MojoGrimoire.Check.noIndexValue 6277368124012135529

MojoGrimoire.Check.shownNumbers 9794129121734156723

MojoGrimoire.Check.numeric 11270079624706028851

MojoGrimoire.Check.fitsType 4343405105309640311

MojoGrimoire.Check.countedElem 16997763437640426738

MojoGrimoire.Check.joinedType 18444672985686818292

MojoGrimoire.Check.IndexForm 17918127373979031670

MojoGrimoire.Check.declaredForm 11545861588610236757

MojoGrimoire.Check.IndexForm.misfit 1039719179990911283

MojoGrimoire.Check.calledForm 348791579083173112

MojoGrimoire.Check.calledType 11547241791558400175

MojoGrimoire.Check.methodForms 7789640768494806457

MojoGrimoire.Check.methodType 17161889262237649691

MojoGrimoire.Check.namedMethodType 18052073509444015557
```
