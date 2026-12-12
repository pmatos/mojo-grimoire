import VersoManual
import MojoGrimoire.Soundness.StructElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads and constructions keep their form" =>

:::moduleDocs
:::

In a function that owns no slot to destroy, the expressions with struct parameters keep their form. A field read is a place of fields, with no index, so it has no temporary to name and nothing to destroy inside it. An element `xs[i]` of a list variable keeps its form because its index does. A fieldwise or explicit construction, like a call of a function, returns a value, never a reference, and no subscript in it is read late.

:::readable MojoGrimoire.Soundness.tempPlace_fields MojoGrimoire.Soundness.elabPlace_fields
A place of fields keeps its form, and nothing is destroyed at it.
:::

:::readable MojoGrimoire.Soundness.NoOrigins MojoGrimoire.Soundness.OpFunctions.noOrigins
*Definition: calls that return values.* Every call of a function that runs no code of a struct, and every construction, returns a value, not a reference. So it is in a program of the fragment of struct parameters.
:::

:::readable MojoGrimoire.Soundness.lateGetter_constructs MojoGrimoire.Soundness.lateGetter_field MojoGrimoire.Soundness.opArg_call MojoGrimoire.Soundness.opArg_not_late MojoGrimoire.Soundness.opArg_place MojoGrimoire.Soundness.opArg_cases MojoGrimoire.Soundness.opArg_noTemps MojoGrimoire.Soundness.opArgs_noTemps
No construction and no call of a function admitted here is a subscript read late. An argument that is a call calls a function or constructs a struct, under no struct parameter's name, and a place is a variable, a place of fields, or an element of a list variable. An argument can also be a literal or an operator on expressions. A forwarded argument is a variable or a sequence of fields with no index. No argument contains a named temporary.
:::

:::readable MojoGrimoire.Soundness.tempExpr_field MojoGrimoire.Soundness.tempArgs_field MojoGrimoire.Soundness.tempPrintArgs
When every call returns a value, naming temporaries keeps every argument and every list of arguments, including string literals in print statements.
:::

:::readable MojoGrimoire.Soundness.elabExpr_field MojoGrimoire.Soundness.elabOps_field
With no owned slot to destroy, a call passes no releases to its operands. Each argument and each list of arguments keeps its form.
:::

:::readable MojoGrimoire.Soundness.buildPlaces_field MojoGrimoire.Soundness.buildInPlace_field MojoGrimoire.Soundness.printOps_field MojoGrimoire.Soundness.assign_field MojoGrimoire.Soundness.elabReturn_field
With no owned slot to destroy, the scalar arguments and literal text of a print statement, an assignment to a variable and the value of a `return` keep their form. The value of a call needs no destruction, so assigning it to a variable destroys nothing more.
:::

```pins
MojoGrimoire.Soundness.tempPrintArgs 1337819602823936889

MojoGrimoire.Soundness.tempPlace_fields 6819454841247059117

MojoGrimoire.Soundness.elabPlace_fields 10677682899580136304

MojoGrimoire.Soundness.NoOrigins 4270707247190482866

MojoGrimoire.Soundness.OpFunctions.noOrigins 15768404065154046991

MojoGrimoire.Soundness.lateGetter_constructs 6927095217802254309

MojoGrimoire.Soundness.lateGetter_field 17685721102747915103

MojoGrimoire.Soundness.opArg_call 328576581630185666

MojoGrimoire.Soundness.opArg_not_late 11533643881976706421

MojoGrimoire.Soundness.opArg_place 18436458667512243666

MojoGrimoire.Soundness.opArg_cases 9187091217100352276

MojoGrimoire.Soundness.opArg_noTemps 14339684012545615580

MojoGrimoire.Soundness.opArgs_noTemps 9885846791715052688

MojoGrimoire.Soundness.tempExpr_field 14619971568479482236

MojoGrimoire.Soundness.tempArgs_field 16020726980279548713

MojoGrimoire.Soundness.elabExpr_field 12848886775408785771

MojoGrimoire.Soundness.elabOps_field 972431673591666682

MojoGrimoire.Soundness.buildPlaces_field 11013074977808191053

MojoGrimoire.Soundness.buildInPlace_field 13292056511377348237

MojoGrimoire.Soundness.printOps_field 16359697838206758584

MojoGrimoire.Soundness.assign_field 10759595280950419763

MojoGrimoire.Soundness.elabReturn_field 17587402302131639197
```
