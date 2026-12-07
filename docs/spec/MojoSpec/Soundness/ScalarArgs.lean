import VersoManual
import MojoGrimoire.Soundness.ScalarArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the arguments of a call" =>

:::moduleDocs (fingerprint := "26982188207169818")
:::

A call to a function whose parameters are `Int` or `Bool` values, passed `read`, `var` or `mut`, evaluates its arguments, left to right, and then reads each of them into a value, or, for a `mut` parameter, passes the cell of the variable passed. A variable passed by value is located when it is evaluated and read only once every argument is evaluated. A later argument may call a function that overwrites the cell of a variable located before it, with a scalar of the same type.

:::readable MojoGrimoire.Soundness.ArgAt MojoGrimoire.Soundness.ArgAt.overwrite MojoGrimoire.Soundness.PendingAt MojoGrimoire.Soundness.PendingAt.overwrite (fingerprint := "12590998726124234502")
An argument for a scalar parameter as a call receives it is a value of the parameter's type or, for a `mut` parameter, the root of the cell of a variable that holds a scalar of the type. Evaluated but not yet read, it is the copy of an operand of the parameter's type, the load of such an operand, or such an argument. Either keeps its type in every store that overwrites its own.
:::

:::readable MojoGrimoire.Soundness.operandValue MojoGrimoire.Soundness.pendingValue MojoGrimoire.Soundness.OperandAt.loadExact MojoGrimoire.Soundness.OperandAt.value MojoGrimoire.Soundness.pendingValues_args MojoGrimoire.Soundness.operandVar (fingerprint := "18170190921407361706")
An operand reads as the value it is, or as the value in its cell; an evaluated argument reads as the value of its operand, or as the argument it already is. Loading an operand of a scalar type only reads, and gives the value it reads as, which has the type. Evaluated arguments of scalar parameters, read from a store, give an argument of each parameter in that store. A variable as an operand is located, not read: the operand is its cell, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.lateCall_free MojoGrimoire.Soundness.copiedTest_free MojoGrimoire.Soundness.lateCall_typed MojoGrimoire.Soundness.copiedTest_typed (fingerprint := "12603371188524800479")
A call that runs no code of a struct is no subscript read late, and no truth test that copies its operand into a `var self`. The typing of a scalar expression records that each of its calls runs no code of a struct, so no typed scalar operand is either.
:::

:::readable MojoGrimoire.Soundness.prepareVar (fingerprint := "1398184797492807432")
A variable passed to a scalar parameter is located, not read: it is passed as a copy of its cell to a `var` parameter, as a load of its cell to a `read` one, and as its cell to a `mut` one, and nothing changes. Its value is read once every argument is evaluated.
:::

:::readable MojoGrimoire.Soundness.cellOf MojoGrimoire.Soundness.placeLocs MojoGrimoire.Soundness.placeLocs_cons MojoGrimoire.Soundness.prepareArg_scalar (fingerprint := "10802554733984936461")
The cell of a name is the cell its binding has. The cells that evaluated arguments pass by reference are those of their places, in order. When every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating, without reading it, a typed scalar expression of the type of a scalar parameter, which runs at that type and is a variable when the parameter is `mut`, gives an argument of the parameter, evaluated but not yet read, overwrites the store for the variables, and passes by reference the cell of the variable passed `mut`, if any.
:::

:::readable MojoGrimoire.Soundness.argsOrder MojoGrimoire.Soundness.argsDone (fingerprint := "5900628621258997571")
*The order of a call's arguments.* The first argument is evaluated, without being read, from the machine the evaluation of the arguments starts from, and the others, left to right, from the machine it leaves. Once every argument is evaluated, the evaluated arguments are given in the order of the arguments, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.ArgsRun MojoGrimoire.Soundness.evalArgs_scalar (fingerprint := "5558452582294015259")
*Definition: the arguments of a call run.* There is one argument for each parameter of the function, and each is a scalar expression of its parameter's type that runs at it; the argument of a `mut` parameter is a variable, and no variable is passed to two `mut` parameters. When every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating such arguments for scalar parameters gives, after the arguments already evaluated, one evaluated argument for each parameter, an argument of it in the final store, passes by reference the cells of the variables passed `mut`, in order, and overwrites the store for the variables.
:::
