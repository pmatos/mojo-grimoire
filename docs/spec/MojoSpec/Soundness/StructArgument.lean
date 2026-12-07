import VersoManual
import MojoGrimoire.Soundness.StructArgument
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an argument by its form" =>

:::moduleDocs (fingerprint := "9002740331860178831")
:::

An argument of the fragment is validated by its form. A variable is passed by value to a `read` or `var` scalar parameter, and as itself to a `mut` one. A field read of a struct parameter is typed by the struct declarations, and rejected when passed `mut`. Any other argument, a literal, a call, a construction or an operator, is passed by value, or located nowhere when its parameter takes it by reference; passed `mut`, it is rejected. Each argument is typed at its parameter's type, and gives the place it is read from, if it is one.

:::readable MojoGrimoire.Soundness.ScalarCheck.checkArg_expr (fingerprint := "2481823335858555797")
An argument that is neither a place nor a literal list is validated as an operand passed to its parameter, as any expression is.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.notPlaceMut (fingerprint := "11275790854153051344")
An argument that is no place cannot be passed to a `mut` parameter: validation rejects it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.nonPlaceArgument (fingerprint := "2821134128103118078")
An argument that is no place, passed to a parameter that does not take it `mut`, is typed at the parameter's type and read from no place: it is passed by value, or located nowhere.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.fieldArgument (fingerprint := "2130641875617683554")
A field read passed to a parameter is typed at the parameter's type and read from its place, and is not passed `mut`.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarArgument MojoGrimoire.Soundness.ScalarCheck.scalarArguments (fingerprint := "9963231074929340010")
An argument passed to a parameter that may take it is typed at the parameter's type, gives the place it is read from, and is a variable when the parameter is `mut`. The arguments of a call, in order, are one for each parameter.
:::
