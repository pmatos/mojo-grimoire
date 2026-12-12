import VersoManual
import MojoGrimoire.Soundness.StructCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call once its callee is found" =>

:::moduleDocs
:::

A call can pass both mutable scalar variables and read-only struct places. The latter may overlap. The variables passed to mutable parameters must be changeable and must reach distinct roots. After validating all arguments, the call rechecks the places read and records changes only to the mutable roots.

:::readable MojoGrimoire.Soundness.ScalarTypedAs.valueOrStruct
Every expression with a typing derivation has a value type or constructs a struct.
:::

:::readable MojoGrimoire.Soundness.opExpr_notConstruct MojoGrimoire.Soundness.opExpr_free MojoGrimoire.Soundness.LocalVars.unnamed
An expression of the fragment is no construction, the function it calls runs no code of a struct, and a variable that no struct parameter names is a scalar or a list.
:::

:::readable MojoGrimoire.Soundness.opActuals_parts MojoGrimoire.Soundness.checkForwarded
A forwarded argument is a place rooted in a read-only struct binding and paired with a read-only struct parameter. Validation reads the place, determines the type at the end of its path and requires that type to match the parameter. The read is recorded at the place itself.
:::

:::readable MojoGrimoire.Soundness.scalarRecheckLiterals
The arguments of the fragment hold no literal to read again once every argument is evaluated.
:::

:::readable MojoGrimoire.Soundness.typed_fields
For a fieldwise construction, the initializer takes one `var` parameter per field. Each argument has the type of the corresponding field.
:::

:::readable MojoGrimoire.Soundness.sigCallReads
This rule applies to functions and to fieldwise and explicit initializers. Suppose the signature has no origin, the arguments meet the parameter requirements and no list element is passed to a mutable parameter. An initializer may forward a borrowed struct or one of its struct fields. Its receiver under construction cannot serve as the read-only root. No field may be passed directly to a mutable parameter in this frame. After the signature is found, validation changes only the record of changes. Success finds one argument of its parameter's type for each parameter, a variable that may be changed for each `mut` parameter, no two of which reach the same variable, and gives the signature's result.
:::

```pins
MojoGrimoire.Soundness.ScalarTypedAs.valueOrStruct 6750590753450560469

MojoGrimoire.Soundness.opExpr_notConstruct 16977601704707362580

MojoGrimoire.Soundness.opExpr_free 16160433378539283721

MojoGrimoire.Soundness.LocalVars.unnamed 2164733644200147806

MojoGrimoire.Soundness.scalarRecheckLiterals 1864196873284082553

MojoGrimoire.Soundness.typed_fields 17780597623482696226

MojoGrimoire.Soundness.sigCallReads 14022148934983757663

MojoGrimoire.Soundness.opActuals_parts 2468062644593330276

MojoGrimoire.Soundness.checkForwarded 2654814441431670488
```
