import VersoManual
import MojoGrimoire.Soundness.ScalarCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of scalar variable reads" =>

:::moduleDocs (fingerprint := "12776417316667142589")
:::

On a reachable path, reading an owned integer or Boolean variable requires its entire value to be definitely initialized. The same initialization requirement applies when the expression yields a copy or a reference.

:::readable MojoGrimoire.Soundness.Strict MojoGrimoire.Soundness.ScalarMode (fingerprint := "16404135420553853325")
Ownership is validated at a point that is reachable, in the flow phase. Elsewhere, in unreachable code or in the type phase, validation checks only names and types. The scalar results hold in both phases, as long as validation is not asked to run every check everywhere.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.indicesOf_var MojoGrimoire.Soundness.ScalarCheck.lookup_found MojoGrimoire.Soundness.ScalarCheck.typeOf_var (fingerprint := "6134703406487713033")
A variable name denotes its innermost matching binding. Its place has the type declared by that binding. Resolving a plain name preserves the validation state and introduces no subscript to validate.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.bindOk MojoGrimoire.Soundness.ScalarCheck.bindError (fingerprint := "2196382748552196292")
For consecutive validation steps, the second step takes the value and state produced by the first. An error in the first step ends validation there.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.readPlace_owned MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable MojoGrimoire.Soundness.ScalarCheck.usePlace_unreadable (fingerprint := "2821005763238442718")
On a reachable path, the whole value must be initialized. A moved or uninitialized part invalidates both a copy and a reference. Unreachable paths still undergo name and type validation.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.implicitScalar MojoGrimoire.Soundness.ScalarCheck.usePlace_readable (fingerprint := "17378583465197853747")
Integers and Booleans admit implicit copying. Reading or copying an available scalar gives its declared type and preserves the validation state.
:::

:::readable MojoGrimoire.Soundness.unknownVariable (fingerprint := "17132939247555837839")
An unbound name is invalid in both copy and reference contexts.
:::

:::readable MojoGrimoire.Soundness.checkedVariable (fingerprint := "694275540998438770")
A valid use of an owned integer or Boolean variable on a reachable path has the declared type. The variable is definitely initialized, and its use preserves the validation state.
:::

:::readable MojoGrimoire.Soundness.evalCheckedVariable (fingerprint := "15482209415407310613")
When the store agrees with the bindings of a live frame of owned scalars, evaluating a valid variable read returns a value of its declared type or exhausts a step or depth budget. A successful read preserves the execution state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.flowCheckAt_loose MojoGrimoire.Soundness.ScalarCheck.readPlace_loose MojoGrimoire.Soundness.readPlaceAs MojoGrimoire.Soundness.checkedVariableAs (fingerprint := "12504904882820031804")
Where ownership is not validated, the checks of ownership are skipped, and reading an owned scalar variable succeeds whatever its initialization, changing nothing. Reading an owned scalar local therefore gives its type and keeps the state in either case; where ownership is validated, the local is initialized. A valid use of an owned scalar variable therefore has its declared type and preserves the validation state in either phase of validation, whether or not it is reachable; where ownership is validated, the variable is initialized.
:::
