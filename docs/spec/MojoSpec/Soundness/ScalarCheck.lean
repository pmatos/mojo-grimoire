import VersoManual
import MojoGrimoire.Soundness.ScalarCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of scalar variable reads" =>

:::moduleDocs (fingerprint := "8028818678540583183")
:::

An owned integer or Boolean variable may be read wherever its entire value is definitely initialized. The same initialization requirement applies when the expression yields a copy or a reference.

:::readable MojoGrimoire.Soundness.ScalarCheck.indicesOf_var MojoGrimoire.Soundness.ScalarCheck.lookup_found MojoGrimoire.Soundness.ScalarCheck.typeOf_var (fingerprint := "6134703406487713033")
A variable name denotes its innermost matching binding. Its place has the type declared by that binding. Resolving a plain name preserves the validation state and introduces no subscript to validate.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.bindOk MojoGrimoire.Soundness.ScalarCheck.bindError (fingerprint := "2196382748552196292")
For consecutive validation steps, the second step takes the value and state produced by the first. An error in the first step ends validation there.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.readPlace_owned MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable MojoGrimoire.Soundness.ScalarCheck.usePlace_unreadable (fingerprint := "12522816772359251618")
A read requires the whole value to be initialized. A moved or uninitialized part invalidates the read in both copy and reference contexts.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.implicitScalar MojoGrimoire.Soundness.ScalarCheck.usePlace_readable (fingerprint := "17378583465197853747")
Integers and Booleans admit implicit copying. Reading or copying an available scalar gives its declared type and preserves the validation state.
:::

:::readable MojoGrimoire.Soundness.unknownVariable (fingerprint := "17132939247555837839")
An unbound name is invalid in both copy and reference contexts.
:::

:::readable MojoGrimoire.Soundness.checkedVariable (fingerprint := "9100178773901047931")
A valid use of an owned integer or Boolean variable has the declared type. The variable is definitely initialized, and its use preserves the validation state.
:::

:::readable MojoGrimoire.Soundness.evalCheckedVariable (fingerprint := "4650363554571782695")
When the store agrees with the bindings of a live frame of owned scalars, evaluating a valid variable read returns a value of its declared type or exhausts a step or depth budget. A successful read preserves the execution state.
:::
