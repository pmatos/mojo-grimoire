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
MojoGrimoire.Soundness.structParam 16801854492040210338

MojoGrimoire.Soundness.structParams 13232759934972907074

MojoGrimoire.Soundness.structParam_ty 12767146338011573960

MojoGrimoire.Soundness.structParam_scalar 2153943427357446888

MojoGrimoire.Soundness.structParams_scalar 4779308214843398896

MojoGrimoire.Soundness.placeRoot 17825292538916358657

MojoGrimoire.Soundness.pathTy 17029991873182818657

MojoGrimoire.Soundness.fieldRead 12298760021301331776

MojoGrimoire.Soundness.forwardPlace 8071934514086032725
```
