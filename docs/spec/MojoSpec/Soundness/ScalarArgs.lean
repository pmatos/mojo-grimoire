import VersoManual
import MojoGrimoire.Soundness.ScalarArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the arguments of a call" =>

:::moduleDocs
:::

A call evaluates arguments from left to right. A scalar variable passed by value is located during evaluation and read once all arguments have been evaluated. A later argument may call a function or construct a struct whose explicit initializer changes the scalar in that cell. A mutable parameter receives the variable's cell, possibly through a reference. A read-only struct parameter receives a place in the caller's store or a temporary by reference. A read-only list parameter can borrow a list variable at the root of its cell. Later scalar overwrites preserve both struct and list cells.

:::readable MojoGrimoire.Soundness.ArgAt MojoGrimoire.Soundness.ArgAt.overwrite MojoGrimoire.Soundness.PendingAt MojoGrimoire.Soundness.PendingAt.overwrite
A scalar argument is a value or, for a mutable parameter, a place. A mutable argument can name a scalar at a cell root. With mutable field arguments enabled it can also name a whole struct or a scalar field. A place borrowed from a struct cell is at or below a binding of the caller. A read-only struct argument names a whole value of the parameter's type. It may name a temporary at its root, a struct in a caller's cell, or a field of that struct. A read-only list argument names a cell of the caller with the same declared type as the parameter. Each element must have the declared element type. An evaluated argument awaiting its read is the copy of an operand of the parameter's type, the load of such an operand, or such an argument. In a valid program, an argument awaiting its read and an argument already received both keep their type across overwrites, including writes to permitted fields. When no field writes are permitted, the same rule holds without the validity assumption.
:::

:::readable MojoGrimoire.Soundness.operandValue MojoGrimoire.Soundness.pendingValue MojoGrimoire.Soundness.OperandAt.loadExact MojoGrimoire.Soundness.OperandAt.notStruct MojoGrimoire.Soundness.OperandAt.value MojoGrimoire.Soundness.pendingValues_args MojoGrimoire.Soundness.operandVar
An operand reads as the value it is, or as the part of its cell at its path; an evaluated argument reads as the value of its operand, or as the argument it already is. Loading an operand only reads, and gives the value it reads as. An operand of a scalar type reads as a value of the type, and no operand has a struct type. Evaluated arguments of scalar parameters and of parameters of a struct type, read from a store, give an argument of each parameter in that store. A variable as an operand is located, not read: the operand is its cell, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.lateCall_free MojoGrimoire.Soundness.copiedTest_free MojoGrimoire.Soundness.lateCall_typed MojoGrimoire.Soundness.copiedTest_typed
A call that runs no code of a struct is no subscript read late, and no truth test that copies its operand into a `var self`. The typing of a scalar expression records that each of its calls runs no code of a struct or constructs one, so no typed scalar operand is either, and none is a test of a struct by its `__bool__`.
:::

:::readable MojoGrimoire.Soundness.prepareVar
A variable passed to a scalar parameter is located, not read: it is passed as a copy of its cell to a `var` parameter, as a load of its cell to a `read` one, and as its cell to a `mut` one, and nothing changes. Its value is read once every argument is evaluated.
:::

:::readable MojoGrimoire.Soundness.cellOf MojoGrimoire.Soundness.placeLocs MojoGrimoire.Soundness.placeLocs_cons MojoGrimoire.Soundness.prepareArg_scalar
The cell of a name is the cell its binding has. The mutable places of evaluated arguments are the places paired with mutable parameters, in order. A repeated read-only place contributes no mutable cell. When every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating, without reading it, a typed expression of the type of a scalar parameter, a field read included, which runs at that type and is a variable when the parameter is `mut`, gives an argument of the parameter, evaluated but not yet read, overwrites the store for the variables, passes by reference the cell of the variable passed `mut`, if any, and leaves no temporary of an element of an `Int`.
:::

:::readable MojoGrimoire.Soundness.argsOrder MojoGrimoire.Soundness.argsDone
*The order of a call's arguments.* The first argument is evaluated, without being read, from the machine the evaluation of the arguments starts from, and the temporary it is passed as when it is the element of an `Int` is made then; the others, left to right, from the machine it leaves. Once every argument is evaluated, the evaluated arguments are given in the order of the arguments, and nothing changes.
:::

:::readable MojoGrimoire.Soundness.ArgsRunAt MojoGrimoire.Soundness.ArgsRun
*Definition: the arguments of a call run.* There is one argument for each parameter of the function, and each has its parameter's type and runs at it: a scalar expression for a scalar parameter, a construction or a forwarded place for a struct parameter. In this argument rule, each `mut` argument is a variable that may be changed, and no two reach the same variable. The conditions for evaluation of each argument include the permitted field writes of the caller.
:::

```pins
MojoGrimoire.Soundness.ArgAt 10893435013112147893

MojoGrimoire.Soundness.ArgAt.overwrite 16425954261045871652

MojoGrimoire.Soundness.PendingAt 11888704937460327089

MojoGrimoire.Soundness.PendingAt.overwrite 15044114125523736731

MojoGrimoire.Soundness.operandValue 13484327457421217715

MojoGrimoire.Soundness.pendingValue 18374715097545533701

MojoGrimoire.Soundness.OperandAt.loadExact 5899920864605472878

MojoGrimoire.Soundness.OperandAt.notStruct 11405202988847301174

MojoGrimoire.Soundness.OperandAt.value 5658032018264793056

MojoGrimoire.Soundness.pendingValues_args 16584384565042873302

MojoGrimoire.Soundness.operandVar 14468557996805073086

MojoGrimoire.Soundness.lateCall_free 1044346051418231689

MojoGrimoire.Soundness.copiedTest_free 4106014485119350256

MojoGrimoire.Soundness.lateCall_typed 4914352163160195800

MojoGrimoire.Soundness.copiedTest_typed 3951399755979803181

MojoGrimoire.Soundness.prepareVar 1398184797492807432

MojoGrimoire.Soundness.cellOf 4262507380303527751

MojoGrimoire.Soundness.placeLocs 4234377016325789463

MojoGrimoire.Soundness.placeLocs_cons 12811016912881766882

MojoGrimoire.Soundness.prepareArg_scalar 11192022510208399819

MojoGrimoire.Soundness.argsOrder 3399913111098497866

MojoGrimoire.Soundness.argsDone 1081562723607889948

MojoGrimoire.Soundness.ArgsRun 5326599538779783851

MojoGrimoire.Soundness.ArgsRunAt 10258858872478356835
```
