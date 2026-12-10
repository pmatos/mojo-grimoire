import VersoManual
import MojoGrimoire.Soundness.StructElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads and constructions keep their form" =>

:::moduleDocs (fingerprint := "6175875536212670536")
:::

In a function that owns no slot to destroy, the expressions with struct parameters keep their form. A field read is a place of fields, with no index, so it has no temporary to name and nothing to destroy inside it. An element `xs[i]` of a list variable keeps its form because its index does. A construction, like a call of a function, returns a value, never a reference, and no subscript in it is read late.

:::readable MojoGrimoire.Soundness.tempPlace_fields MojoGrimoire.Soundness.elabPlace_fields (fingerprint := "6934306641167976994")
A place of fields keeps its form, and nothing is destroyed at it.
:::

:::readable MojoGrimoire.Soundness.NoOrigins MojoGrimoire.Soundness.OpFunctions.noOrigins (fingerprint := "17072125649029856158")
*Definition: calls that return values.* Every call of a function that runs no code of a struct, and every construction, returns a value, not a reference. So it is in a program of the fragment of struct parameters.
:::

:::readable MojoGrimoire.Soundness.lateGetter_constructs MojoGrimoire.Soundness.lateGetter_field MojoGrimoire.Soundness.opArg_call MojoGrimoire.Soundness.opArg_not_late MojoGrimoire.Soundness.opArg_place MojoGrimoire.Soundness.opArg_cases MojoGrimoire.Soundness.opArg_noTemps MojoGrimoire.Soundness.opArgs_noTemps (fingerprint := "4024471741339205147")
No construction and no call of a function admitted here is a subscript read late. An argument that is a call calls a function or constructs a struct, under no struct parameter's name, and a place is a variable, a place of fields, or an element of a list variable. An argument can also be a literal or an operator on expressions. No argument contains a named temporary.
:::

:::readable MojoGrimoire.Soundness.tempExpr_field MojoGrimoire.Soundness.tempArgs_field (fingerprint := "12811434065701388647")
When every call returns a value, naming temporaries keeps every argument, and every list of arguments.
:::

:::readable MojoGrimoire.Soundness.elabExpr_field MojoGrimoire.Soundness.elabOps_field (fingerprint := "9092827836335928359")
With no owned slot to destroy, every argument, and every list of arguments, keeps its form.
:::

:::readable MojoGrimoire.Soundness.buildPlaces_field MojoGrimoire.Soundness.buildInPlace_field MojoGrimoire.Soundness.printOps_field MojoGrimoire.Soundness.assign_field MojoGrimoire.Soundness.elabReturn_field (fingerprint := "1604253104740119636")
With no owned slot to destroy, the arguments of a print, an assignment to a variable and the value of a `return` keep their form. The value of a call needs no destruction, so assigning it to a variable destroys nothing more.
:::
