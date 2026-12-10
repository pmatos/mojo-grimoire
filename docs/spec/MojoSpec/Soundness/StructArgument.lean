import VersoManual
import MojoGrimoire.Soundness.StructArgument
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an argument by its form" =>

:::moduleDocs
:::

An argument of the fragment is validated by its form. A variable is passed by value to a `read` or `var` scalar parameter, and as itself to a `mut` one, when it may change. A field read of a struct parameter is typed by the struct declarations, and rejected when passed `mut`. An element of a list variable is read by reference for a `read` parameter and copied for a `var` one, and the fragment passes none `mut`. Any other argument, a literal, a call, a construction or an operator, is passed by value, or located nowhere when its parameter takes it by reference; passed `mut`, it is rejected. Each argument is typed at its parameter's type, and gives the place it is read from, if it is one.

:::readable MojoGrimoire.Soundness.ScalarCheck.checkArg_expr
An argument that is neither a place nor a literal list is validated as an operand passed to its parameter, as any expression is.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.notPlaceMut
An argument that is no place cannot be passed to a `mut` parameter: validation rejects it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.nonPlaceArgument
An argument that is no place, passed to a parameter that does not take it `mut`, is typed at the parameter's type and read from no place: it is passed by value, or located nowhere.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.fieldArgument
A field read passed to a parameter is typed at the parameter's type and read from its place, and is not passed `mut`.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.requireMutableVar
Requiring that a variable may change changes nothing, and succeeds only when the variable, where it is in scope, may be changed.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarArgument MojoGrimoire.Soundness.ScalarCheck.scalarArguments
An argument passed to a parameter that may take it, and that is no element when the parameter is `mut`, is typed at the parameter's type, gives the place it is read from, and is a variable that may be changed when the parameter is `mut`. The arguments of a call, in order, are one for each parameter.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.checkArg_expr 6554162571185909347

MojoGrimoire.Soundness.ScalarCheck.notPlaceMut 16063861618800880572

MojoGrimoire.Soundness.ScalarCheck.nonPlaceArgument 11497406921548131236

MojoGrimoire.Soundness.ScalarCheck.fieldArgument 514875181167614633

MojoGrimoire.Soundness.ScalarCheck.scalarArgument 17311444405277300928

MojoGrimoire.Soundness.ScalarCheck.scalarArguments 11554097806214489836

MojoGrimoire.Soundness.ScalarCheck.requireMutableVar 11534762658041808385
```
