import VersoManual
import MojoGrimoire.Soundness.ScalarArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the arguments of a call" =>

:::moduleDocs (fingerprint := "9955849225364585982")
:::

A call to a function whose parameters are `Int` or `Bool` values, passed `read`, `var` or `mut`, or `read` structs, evaluates its arguments, left to right, and then reads each of them into a value, or, for a `mut` parameter, passes the cell of the variable passed. A variable passed by value is located when it is evaluated and read only once every argument is evaluated. A later argument may call a function that overwrites the cell of a variable located before it, with a scalar of the same type. A construction passed to a `read` struct parameter is passed as a temporary, whose cell no later argument overwrites.

:::readable MojoGrimoire.Soundness.ArgAt MojoGrimoire.Soundness.Overwrites.struct MojoGrimoire.Soundness.ArgAt.overwrite MojoGrimoire.Soundness.PendingAt MojoGrimoire.Soundness.PendingAt.overwrite (fingerprint := "357460027651005516")
An argument for a parameter as a call receives it is a value of the parameter's scalar type, or, for a `mut` parameter, the root of the cell of a variable that holds a scalar of the type, or, for a `read` parameter of a struct type, the root of the cell of a temporary that holds a whole value of the type. Evaluated but not yet read, it is the copy of an operand of the parameter's type, the load of such an operand, or such an argument. An overwrite of a store changes only scalars, so a cell that holds a whole struct keeps it, and an argument, evaluated or received, keeps its type in every store that overwrites its own.
:::

:::readable MojoGrimoire.Soundness.operandValue MojoGrimoire.Soundness.pendingValue MojoGrimoire.Soundness.OperandAt.loadExact MojoGrimoire.Soundness.OperandAt.notStruct MojoGrimoire.Soundness.OperandAt.value MojoGrimoire.Soundness.pendingValues_args MojoGrimoire.Soundness.operandVar (fingerprint := "15534333253925260256")
An operand reads as the value it is, or as the part of its cell at its path; an evaluated argument reads as the value of its operand, or as the argument it already is. Loading an operand only reads, and gives the value it reads as. An operand of a scalar type reads as a value of the type, and no operand has a struct type. Evaluated arguments of scalar parameters and of parameters of a struct type, read from a store, give an argument of each parameter in that store. A variable as an operand is located, not read: the operand is its cell, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.lateCall_free MojoGrimoire.Soundness.copiedTest_free MojoGrimoire.Soundness.lateCall_typed MojoGrimoire.Soundness.copiedTest_typed (fingerprint := "12603371188524800479")
A call that runs no code of a struct is no subscript read late, and no truth test that copies its operand into a `var self`. The typing of a scalar expression records that each of its calls runs no code of a struct or constructs one, so no typed scalar operand is either.
:::

:::readable MojoGrimoire.Soundness.prepareVar (fingerprint := "1398184797492807432")
A variable passed to a scalar parameter is located, not read: it is passed as a copy of its cell to a `var` parameter, as a load of its cell to a `read` one, and as its cell to a `mut` one, and nothing changes. Its value is read once every argument is evaluated.
:::

:::readable MojoGrimoire.Soundness.cellOf MojoGrimoire.Soundness.placeLocs MojoGrimoire.Soundness.placeLocs_cons MojoGrimoire.Soundness.prepareArg_scalar (fingerprint := "795714172867722945")
The cell of a name is the cell its binding has. The cells that evaluated arguments pass by reference are those of their places, in order. When every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating, without reading it, a typed expression of the type of a scalar parameter, a field read included, which runs at that type and is a variable when the parameter is `mut`, gives an argument of the parameter, evaluated but not yet read, overwrites the store for the variables, passes by reference the cell of the variable passed `mut`, if any, and leaves no temporary of an element of an `Int`.
:::

:::readable MojoGrimoire.Soundness.argsOrder MojoGrimoire.Soundness.argsDone (fingerprint := "14458351159412779765")
*The order of a call's arguments.* The first argument is evaluated, without being read, from the machine the evaluation of the arguments starts from, and the temporary it is passed as when it is the element of an `Int` is made then; the others, left to right, from the machine it leaves. Once every argument is evaluated, the evaluated arguments are given in the order of the arguments, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.ArgsRun (fingerprint := "12917397972001864461")
*Definition: the arguments of a call run.* There is one argument for each parameter of the function, and each has its parameter's type and runs at it: a scalar expression for a scalar parameter, a construction for a struct parameter. The argument of a `mut` parameter is a variable that may be changed, and no variable is passed to two `mut` parameters.
:::
