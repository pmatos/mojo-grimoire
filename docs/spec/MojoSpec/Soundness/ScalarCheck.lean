import VersoManual
import MojoGrimoire.Soundness.ScalarCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of scalar variable reads" =>

:::moduleDocs (fingerprint := "16816054406956685956")
:::

On a reachable path, reading an integer or Boolean variable, owned, `read` or `mut`, requires its entire value to be definitely initialized. The same initialization requirement applies when the expression yields a copy or a reference.

:::readable MojoGrimoire.Soundness.Strict MojoGrimoire.Soundness.ScalarMode MojoGrimoire.Soundness.ScalarMode.changes (fingerprint := "5022106365715920775")
Ownership is validated at a point that is reachable, in the flow phase. Elsewhere, in unreachable code or in the type phase, validation checks only names and types. The scalar results hold in both phases, as long as validation is not asked to run every check everywhere. The mode of a state does not depend on the changes it records.
:::

:::readable MojoGrimoire.Soundness.RefLocal MojoGrimoire.Soundness.LocalVars (fingerprint := "18340412268128115892")
*Definition: the variables of a function with list variables, references and struct parameters.* A reference of the function is one that its reference names name. It is no list variable and no struct parameter, it is an `Int` or a `Bool`, and its only origin is a whole variable; it may point into no temporary. Every other variable is held as a scalar variable is, owned, `read` or `mut`, and no reference name names it. One that the function's struct parameters name is `read` and of the struct type they give it. Any other is an `Int` or a `Bool` unless the function's list variables name it, and then a list of either.
:::

:::readable MojoGrimoire.Soundness.LocalVars.access MojoGrimoire.Soundness.LocalVars.notScalarAccess MojoGrimoire.Soundness.LocalVars.scalar MojoGrimoire.Soundness.LocalVars.list MojoGrimoire.Soundness.LocalVars.ty MojoGrimoire.Soundness.LocalVars.struct MojoGrimoire.Soundness.LocalVars.varOrigins (fingerprint := "16799899601350387295")
A variable that no reference name names, or that is neither an `Int` nor a `Bool`, is held as a scalar variable is. One that neither the list variables, the reference names nor the struct parameters name is a scalar. Every variable is a scalar, a list or a struct, and a variable that the struct parameters name is `read` and of the type they give it. Every origin of every reference is a whole variable.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.indicesOf_var MojoGrimoire.Soundness.ScalarCheck.lookup_found MojoGrimoire.Soundness.ScalarCheck.typeOf_var (fingerprint := "6134703406487713033")
A variable name denotes its innermost matching binding. Its place has the type declared by that binding. Resolving a plain name preserves the validation state and introduces no subscript to validate.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.bindOk MojoGrimoire.Soundness.ScalarCheck.bindError (fingerprint := "2196382748552196292")
For consecutive validation steps, the second step takes the value and state produced by the first. An error in the first step ends validation there.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.readPlace_access MojoGrimoire.Soundness.ScalarCheck.readPlace_scalar MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable (fingerprint := "7642989346218831223")
Reading a variable that is owned, `read` or `mut`, and so not a reference bound with `ref`, requires its initialization and gives its type. When the whole value is initialized, the read succeeds with the variable's type and keeps the state. On a reachable path in the flow phase, a moved or uninitialized part makes the read invalid.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.implicitScalar (fingerprint := "10306887581723046194")
Integers and Booleans admit implicit copying, which keeps the validation state.
:::

:::readable MojoGrimoire.Soundness.unknownVariable (fingerprint := "17132939247555837839")
An unbound name is invalid in both copy and reference contexts.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.flowCheckAt_loose MojoGrimoire.Soundness.ScalarCheck.readPlace_loose MojoGrimoire.Soundness.readPlaceAs MojoGrimoire.Soundness.checkedVariableAs (fingerprint := "15176455266484265691")
Where ownership is not validated, the checks of ownership are skipped, and reading a scalar variable, owned, `read` or `mut`, succeeds whatever its initialization, changing nothing. Reading such a variable therefore gives its type and keeps the state in either case; where ownership is validated, the variable is initialized. A valid use of such a variable therefore has its declared type and preserves the validation state in either phase of validation, whether or not it is reachable; where ownership is validated, the variable is initialized.
:::
