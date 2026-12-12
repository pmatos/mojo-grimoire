import VersoManual
import MojoGrimoire.Soundness.StructPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Struct parameters and field paths" =>

:::moduleDocs
:::

A borrowed struct and its fields are places. The declared field types determine which places can supply scalar values and which can be passed on as struct borrows.

:::readable MojoGrimoire.Soundness.structParam MojoGrimoire.Soundness.structParams MojoGrimoire.Soundness.structParam_ty MojoGrimoire.Soundness.structParam_scalar MojoGrimoire.Soundness.structParams_scalar
*Definition: a struct parameter.* A `read` parameter of a struct type of the program that is not used by value. The struct parameters of a function are its parameters of that kind, each with its type. A struct parameter has a struct type; a scalar parameter is none, so a function of scalar parameters has no struct parameter.
:::

:::readable MojoGrimoire.Soundness.placeRoot MojoGrimoire.Soundness.pathTy MojoGrimoire.Soundness.fieldRead
*Definition: a field read.* A place of fields starts from a variable, and its type, when the variable has a type, is the type of its last field, each field declared by the struct of the type before it. A field read is a place of at least one field whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.forwardPlace
A forwarded place is a read-only struct parameter or a sequence of fields of that parameter ending in a struct.
:::

```pins
MojoGrimoire.Soundness.structParam 4260086700018067723

MojoGrimoire.Soundness.structParams 13232759934972907074

MojoGrimoire.Soundness.structParam_ty 12767146338011573960

MojoGrimoire.Soundness.structParam_scalar 2153943427357446888

MojoGrimoire.Soundness.structParams_scalar 4779308214843398896

MojoGrimoire.Soundness.placeRoot 10111818968440336580

MojoGrimoire.Soundness.pathTy 4582878089287343753

MojoGrimoire.Soundness.fieldRead 118436527173936818

MojoGrimoire.Soundness.forwardPlace 16315354127310162104
```
