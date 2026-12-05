import VersoManual
import MojoGrimoire.Soundness.ScalarArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the arguments of a call" =>

:::moduleDocs (fingerprint := "4015548493986945543")
:::

A call to a function whose parameters are `Int` or `Bool` values, passed `read`, `var` or `mut`, evaluates its arguments and then reads each of them into a value, or, for a `mut` parameter, locates the variable passed. Every read only reads the store, so the values are the same whatever the order of the reads. A later argument may call a function that overwrites the cell of a variable located before it, with a scalar of the same type.

:::readable MojoGrimoire.Soundness.ArgAt MojoGrimoire.Soundness.ArgAt.overwrite MojoGrimoire.Soundness.PendingAt MojoGrimoire.Soundness.PendingAt.overwrite MojoGrimoire.Soundness.PendingAt.shape MojoGrimoire.Soundness.PendingAt.rank (fingerprint := "974661482916079042")
An argument for a scalar parameter as a call receives it is a value of the parameter's type or, for a `mut` parameter, the root of the cell of a variable that holds a scalar of the type. Evaluated but not yet read, it is the copy of an operand of the parameter's type, the load of such an operand, or such an argument. Either keeps its type in every store that overwrites its own, and an evaluated argument's rank is at most 2.
:::

:::readable MojoGrimoire.Soundness.operandValue MojoGrimoire.Soundness.pendingValue MojoGrimoire.Soundness.OperandAt.loadExact MojoGrimoire.Soundness.loadArg_scalar MojoGrimoire.Soundness.loadArgs_scalar (fingerprint := "12397947138813807196")
An operand reads as the value it is, or as the value in its cell; an evaluated argument reads as the value of its operand, or as the argument it already is. Loading an operand of a scalar type only reads, and gives the value it reads as, which has the type. Reading an evaluated scalar argument only reads, and gives an argument of its parameter. Reading the evaluated arguments of a call to a function with scalar parameters, one for each parameter, keeps the store and gives one argument for each parameter, the one each evaluated argument reads as.
:::

:::readable MojoGrimoire.Soundness.lateCall_nil MojoGrimoire.Soundness.copiedTest_nil (fingerprint := "1757820002650109873")
In a program with no structs, no argument is a subscript read late, and no expression is a truth test that copies its operand into a `var self`.
:::

:::readable MojoGrimoire.Soundness.cellOf MojoGrimoire.Soundness.placeLocs MojoGrimoire.Soundness.placeLocs_cons MojoGrimoire.Soundness.prepareArg_scalar (fingerprint := "3068872839848735596")
The cell of a name is the cell its binding has. The cells that evaluated arguments pass by reference are those of their places, in order. In a program with no structs, when every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating, without reading it, a scalar expression of the type of a scalar parameter, which runs at that type and is a variable when the parameter is `mut`, gives an argument of the parameter, evaluated but not yet read, overwrites the store for the variables, and passes by reference the cell of the variable passed `mut`, if any.
:::

:::readable MojoGrimoire.Soundness.ArgsRun MojoGrimoire.Soundness.evalArgs_scalar (fingerprint := "558462428814894652")
*Definition: the arguments of a call run.* There is one argument for each parameter of the function, and each is a scalar expression of its parameter's type that runs at it; the argument of a `mut` parameter is a variable, and no variable is passed to two `mut` parameters. In a program with no structs, when every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating such arguments for scalar parameters gives, after the arguments already evaluated, one evaluated argument for each parameter, an argument of it in the final store, passes by reference the cells of the variables passed `mut`, in order, and overwrites the store for the variables.
:::
