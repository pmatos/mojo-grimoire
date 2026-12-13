import VersoManual
import MojoGrimoire.Soundness.StructArgument
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating an argument by its form" =>

:::moduleDocs
:::

An argument of the fragment is validated by its form. A variable is passed by value to a `read` or `var` scalar parameter, and as itself to a `mut` one, when it may change. A field read of a struct parameter or a receiver under construction has the type given by the struct declarations. An element of a list variable is read by reference for a `read` parameter and copied for a `var` one, and the fragment passes none `mut`. Any other argument, a literal, a call, a construction or an operator, is passed by value, or located nowhere when its parameter takes it by reference; passed `mut`, it is rejected. Each argument is typed at its parameter's type, and gives the place it is read from, if it is one.

:::readable MojoGrimoire.Soundness.ScalarCheck.checkArg_expr
An argument that is neither a place nor a literal list is validated as an operand passed to its parameter, as any expression is.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.notPlaceMut
An argument that is no place cannot be passed to a `mut` parameter: validation rejects it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.nonPlaceArgument
An argument that is no place, passed to a parameter that does not take it `mut`, is typed at the parameter's type and read from no place: it is passed by value, or located nowhere.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.mutableFieldArgument
A field of a read-only struct parameter cannot be passed to a mutable parameter. During construction the argument rule excludes every direct field argument at a mutable position, including a field of the receiver.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.requireMutableReads
A successful mutability check preserves the frame and requires the variable at the root of the place to be writable.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.checkedPlaces MojoGrimoire.Soundness.ScalarCheck.checkedArguments
Suppose the arguments have no explicit drops around them. If each argument satisfies its parameter's requirements, validating the list checks the arity, pairs the arguments and parameters in order, and records the places read. When mutable arguments are restricted to variables, each mutable parameter receives a variable that may change.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarArgument MojoGrimoire.Soundness.ScalarCheck.scalarArguments
Consider an argument whose use as a value preserves the bindings. For a mutable parameter, exclude list elements and require a read-only root if the argument is a field. Successful validation gives the parameter’s type and the place read, if any. A mutable parameter must receive a variable that may change. The arguments of a call, in order, are one for each parameter.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.checkArg_expr 6554162571185909347

MojoGrimoire.Soundness.ScalarCheck.notPlaceMut 16063861618800880572

MojoGrimoire.Soundness.ScalarCheck.nonPlaceArgument 11497406921548131236

MojoGrimoire.Soundness.ScalarCheck.mutableFieldArgument 16712591918528990910

MojoGrimoire.Soundness.ScalarCheck.scalarArgument 5552944949322005026

MojoGrimoire.Soundness.ScalarCheck.scalarArguments 12544887196085622679

MojoGrimoire.Soundness.ScalarCheck.requireMutableReads 3477776244480297215

MojoGrimoire.Soundness.ScalarCheck.checkedArguments 17870349820406129293

MojoGrimoire.Soundness.ScalarCheck.checkedPlaces 5113504066808276181
```
