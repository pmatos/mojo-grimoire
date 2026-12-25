import VersoManual
import MojoGrimoire.Comptime.Grant
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a claim gives a type: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.widen MojoGrimoire.Comptime.grantHeld MojoGrimoire.Comptime.withFacts MojoGrimoire.Comptime.reachStruct
*Rule: conformances by a claim.* Where `conforms_to(T, K)` is known, `T` has
what `K` promises, as if its bound named `K`: the methods, the static methods and
the initializers. For a struct with a condition, `conforms_to(B[T], K)` and the
condition are one claim, so each gives the other: where the condition of `K` is
known to hold, `B[T]` is a `K`.
:::

```pins

MojoGrimoire.Comptime.widen 9693503542014959094

MojoGrimoire.Comptime.grantHeld 6774996438695258392

MojoGrimoire.Comptime.withFacts 13450730123892989176

MojoGrimoire.Comptime.reachStruct 9565349879480083679
```
