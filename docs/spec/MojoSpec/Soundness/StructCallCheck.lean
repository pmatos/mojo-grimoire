import VersoManual
import MojoGrimoire.Soundness.StructCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call once its callee is found" =>

:::moduleDocs
:::

A call of the fragment calls a function of the program or the fieldwise initializer of a struct, which takes each field `var`. Once its signature is found, the only locations passed are the variables passed `mut`: each argument has its parameter's type, and a place has the type `Int` or `Bool`, so none goes to a struct parameter. Validation rechecks the places read, records the variables passed `mut` as changed, and gives the signature's result, changing nothing else.

:::readable MojoGrimoire.Soundness.ScalarTypedAs.place_scalar MojoGrimoire.Soundness.ScalarTypedAs.valueOrStruct
A place is typed `Int` or `Bool`, and every typed expression has a value type or is a construction of a struct.
:::

:::readable MojoGrimoire.Soundness.opExpr_notConstruct MojoGrimoire.Soundness.opExpr_free MojoGrimoire.Soundness.LocalVars.unnamed
An expression of the fragment is no construction, the function it calls runs no code of a struct, and a variable that no struct parameter names is a scalar or a list.
:::

:::readable MojoGrimoire.Soundness.NoMutableRef.notRef MojoGrimoire.Soundness.NoMutableRef.plain
When no argument of a `mut` parameter is a variable that names a reference of the function, no variable passed `mut` is one. In a frame of the fragment, such a variable is then no reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.PassedShapes.of_typed
Arguments typed at their parameters' types, with a variable for each `mut` parameter, are where their parameters take them.
:::

:::readable MojoGrimoire.Soundness.scalarRecheckLiterals
The arguments of the fragment hold no literal to read again once every argument is evaluated.
:::

:::readable MojoGrimoire.Soundness.constructSig MojoGrimoire.Soundness.typed_fields
A construction calls the fieldwise initializer of its struct, which takes each field `var`, and arguments typed at its parameters are typed at the struct's fields.
:::

:::readable MojoGrimoire.Soundness.sigCallReads
Validating a call whose signature has no origin and parameters its arguments may be passed to, and which passes no list element and no reference of the function to a `mut` parameter, once the signature is found, changes nothing but the changes it records, whatever misfit the call computes from the state. Success finds one argument of its parameter's type for each parameter, a distinct variable that may be changed and is no reference for each `mut` parameter, and gives the signature's result.
:::

```pins
MojoGrimoire.Soundness.ScalarTypedAs.place_scalar 1549597400893586986

MojoGrimoire.Soundness.ScalarTypedAs.valueOrStruct 6750590753450560469

MojoGrimoire.Soundness.opExpr_notConstruct 16977601704707362580

MojoGrimoire.Soundness.opExpr_free 16160433378539283721

MojoGrimoire.Soundness.LocalVars.unnamed 2164733644200147806

MojoGrimoire.Soundness.NoMutableRef.notRef 7202306249486924214

MojoGrimoire.Soundness.NoMutableRef.plain 7426770214234298931

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.of_typed 2297339771397834610

MojoGrimoire.Soundness.scalarRecheckLiterals 7614416918166899990

MojoGrimoire.Soundness.constructSig 3837528478964868182

MojoGrimoire.Soundness.typed_fields 8187748264273829367

MojoGrimoire.Soundness.sigCallReads 983630620108345815
```
