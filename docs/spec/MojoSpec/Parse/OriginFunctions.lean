import VersoManual
import MojoGrimoire.Parse.OriginFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions with an origin as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.originTy MojoGrimoire.Parse.originNumbers MojoGrimoire.Parse.originTyName
*Rule: the type of a function with an origin in brackets.* `def f[o: ImmOrigin](ref[o] s: S) -> Int` has, as a value,
a type that says which parameters have the same origin. Two such functions have one type if this, their
conventions, their types and their errors agree. The names of the origins do not count.
:::

:::readable MojoGrimoire.Parse.originValues MojoGrimoire.Parse.originsOf MojoGrimoire.Parse.withOriginValues
*Rule: what such a value does.* It can be held by a variable, given as an argument for a type parameter and called.
A call finds the origins from its arguments, and a result that is a reference refers to them.
:::

:::readable MojoGrimoire.Parse.originStruct? MojoGrimoire.Parse.withFunctionStructs
The type is known before the function is read, so that compile-time code can name it.
:::

```pins
MojoGrimoire.Parse.originTy 4803347606498430479

MojoGrimoire.Parse.originNumbers 4328504977361260891

MojoGrimoire.Parse.originTyName 3804201360176071967

MojoGrimoire.Parse.originValues 10438316187837601395

MojoGrimoire.Parse.originsOf 4628318533094331421

MojoGrimoire.Parse.withOriginValues 7796273318783034847

MojoGrimoire.Parse.originStruct? 3661381446946879106

MojoGrimoire.Parse.withFunctionStructs 8774938762370804717
```
