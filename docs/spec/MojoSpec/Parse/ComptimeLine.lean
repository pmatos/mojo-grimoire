import VersoManual
import MojoGrimoire.Parse.ComptimeLine
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Programs with compile-time code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.comptimeLine
*Rule: programs with compile-time code.* A program has compile-time code when
it has the word `comptime`, calls `materialize`, `conforms_to` or `rebind`, declares a
constant, takes a parameter in brackets other than a type bounded by traits, or
names a vector type whose parameters are not written out, or a type that leaves a
parameter open, gives a generic
function a type with arguments of its own, `f[Optional[Int]]`, other than a list
or an array (`appliedArgumentLine`), asks for the name of a function with `reflect_fn`, may give
an assert a place with `location=` (`givesPlaces`), has an operation or a constant of inline MLIR or the name `mlir_value`, or
has a default value that must be computed (`computedDefault`). So does one that may give a
type parameter a pointer or a view (`passesOrigins`), or that visits the pairs of a dictionary of a type
parameter (`visitsOpenPairs`).
The word `comptime` as the name of a method, `s.comptime()`, is no such code.
:::

```pins
MojoGrimoire.Parse.comptimeLine 8295289719525713372
```
