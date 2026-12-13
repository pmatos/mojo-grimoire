import VersoManual
import MojoGrimoire.Soundness.ScalarPrepare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Preparing scalar arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.prepareVar
A variable passed to a scalar parameter is located first. A `var` parameter copies the value and a `read` parameter loads it after every argument has been evaluated. A `mut` parameter borrows the place itself.
:::

:::readable MojoGrimoire.Soundness.prepareArg_value
An argument passed by value can contain a call. Evaluating it may change permitted fields. The argument supplies either the resulting scalar or an operand to read later. It contributes no borrowed place.
:::

:::readable MojoGrimoire.Soundness.prepareArg_scalar
For calls restricted to mutable scalar roots, each mutable argument supplies its variable’s cell. Neither an ordinary scalar nor a variable passed mutably needs a temporary.
:::

```pins
MojoGrimoire.Soundness.prepareVar 1398184797492807432

MojoGrimoire.Soundness.prepareArg_value 15858106240150600064

MojoGrimoire.Soundness.prepareArg_scalar 4883938582175145179
```
