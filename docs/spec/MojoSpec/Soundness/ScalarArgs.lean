import VersoManual
import MojoGrimoire.Soundness.ScalarArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating the arguments of a call" =>

:::moduleDocs (fingerprint := "11543950481375943986")
:::

A call to a function whose parameters are `Int` or `Bool` values, passed `read` or `var`, evaluates its arguments and then reads each of them into a value. Every read only reads the store, so the values are the same whatever the order of the reads. Binding the parameters then gives each value a new cell of its own.

:::readable MojoGrimoire.Soundness.PendingAt MojoGrimoire.Soundness.PendingAt.extend MojoGrimoire.Soundness.PendingAt.shape MojoGrimoire.Soundness.PendingAt.rank (fingerprint := "12387068461423333419")
An argument for a parameter of a scalar type, evaluated but not yet read, is the copy of an operand of the type, the load of such an operand, or a value of the type. It keeps its type in every store that extends its own, and its rank is at most 2.
:::

:::readable MojoGrimoire.Soundness.operandValue MojoGrimoire.Soundness.pendingValue MojoGrimoire.Soundness.OperandAt.loadExact MojoGrimoire.Soundness.loadArg_scalar MojoGrimoire.Soundness.loadArgs_scalar (fingerprint := "10079555621587577")
An operand reads as the value it is, or as the value in its cell; an evaluated argument reads as the value of its operand, or as the argument it already is. Loading an operand of a scalar type only reads, and gives the value it reads as, which has the type. Reading an evaluated scalar argument only reads, and gives a value of its type. Reading the evaluated arguments of a call to a function with scalar parameters, one for each parameter and each of its parameter's type, keeps the store and gives one value for each parameter, of the parameter's type.
:::

:::readable MojoGrimoire.Soundness.allocRoot MojoGrimoire.Soundness.bindParams_scalar (fingerprint := "4234142890566788396")
Allocating a cell pushes it at the end of the store, and gives the root of that cell. Binding the parameters to values of their types, one for each, gives each parameter a cell of its own that holds its value, extends the store, and puts every new cell past the end of the store it starts from.
:::

:::readable MojoGrimoire.Soundness.lateCall_nil MojoGrimoire.Soundness.copiedTest_nil (fingerprint := "1757820002650109873")
In a program with no structs, no argument is a subscript read late, and no expression is a truth test that copies its operand into a `var self`.
:::

:::readable MojoGrimoire.Soundness.prepareArg_scalar (fingerprint := "11386523922207832752")
In a program with no structs, when every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating, without reading it, a scalar expression that runs at the type of a scalar parameter gives an argument of the parameter's type, evaluated but not yet read, and extends the store.
:::

:::readable MojoGrimoire.Soundness.ArgsRun MojoGrimoire.Soundness.evalArgs_scalar (fingerprint := "11721230364368386650")
*Definition: the arguments of a call run.* There is one argument for each parameter of the function, and each is a scalar expression that runs at its parameter's type. In a program with no structs, when every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating such arguments for scalar parameters gives, after the arguments already evaluated, one evaluated argument for each parameter, of the parameter's type in the final store, and extends the store.
:::
