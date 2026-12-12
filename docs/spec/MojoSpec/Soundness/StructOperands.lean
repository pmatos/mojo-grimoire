import VersoManual
import MojoGrimoire.Soundness.StructOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands, fields, and struct constructions" =>

:::moduleDocs
:::

A scalar operand can be a list element, a field of a struct parameter, or an ordinary scalar expression. Struct construction is restricted to call arguments.

:::readable MojoGrimoire.Soundness.constructs MojoGrimoire.Soundness.constructs_free MojoGrimoire.Soundness.constructs_len MojoGrimoire.Soundness.calleeMethod_constructs
*Definition: a construction.* A call constructs a struct when its callee names no method and is not `len`, and names a struct passed by reference. An explicit `__init__` must meet the initializer rules. In its absence, the struct must have `@fieldwise_init` and fields of type `Int`, `Bool` or a struct. A function that runs no code of a struct is no construction, no construction is named `len`, and no construction names a method.
:::

:::readable MojoGrimoire.Soundness.opExpr MojoGrimoire.Soundness.opArg MojoGrimoire.Soundness.opArgs MojoGrimoire.Soundness.opActuals MojoGrimoire.Soundness.opArgs_eq_all MojoGrimoire.Soundness.opArg_not_transfer
*Definition: expressions and arguments.* An expression is an integer or Boolean literal, a variable that is no struct parameter, a field read, a list element read with a scalar index, a call of a function that runs no code of a struct, or of the standard library's `len`, whose arguments are arguments, or an operator on expressions. An argument is an expression, or a construction whose arguments are arguments. No callee is named like a struct parameter. A list of arguments is one whose every element is an argument, and
a transfer $`q\,\hat{}` is no argument.
:::

:::readable MojoGrimoire.Soundness.borrowParams MojoGrimoire.Soundness.opActuals_of_args MojoGrimoire.Soundness.opActuals_nil MojoGrimoire.Soundness.opActuals_cons
A function or an explicit initializer can receive a read-only struct parameter or one of its struct fields by reference. In `f(p, p)` both arguments can refer to the same struct. In `f(o.inner)` the argument refers to a field. Each such argument requires a corresponding read-only struct parameter. A list element cannot be passed to a mutable parameter, including one in an explicit initializer. The first actual argument of an explicit construction corresponds to the parameter after `out self`. A built-in or a fieldwise construction has no parameter for forwarding.
:::

:::readable MojoGrimoire.Soundness.opPrintExpr MojoGrimoire.Soundness.opPrintExpr_iff
*Definition of a print argument.* In a print statement, each argument may be a scalar expression or a string literal. The literal must be a whole argument.
:::

:::readable MojoGrimoire.Soundness.opArg_of_expr MojoGrimoire.Soundness.opExpr_of_scalar MojoGrimoire.Soundness.opArgs_of_scalar
Every expression is an argument. With no struct parameters, every scalar expression whose calls run no code of a struct is an expression, and every list of them a list of arguments.
:::

```pins
MojoGrimoire.Soundness.opPrintExpr 2949590462326561757

MojoGrimoire.Soundness.opPrintExpr_iff 4810175682621305911

MojoGrimoire.Soundness.constructs 10579755956596036647

MojoGrimoire.Soundness.constructs_free 6323724018371747520

MojoGrimoire.Soundness.constructs_len 10941477080560850700

MojoGrimoire.Soundness.calleeMethod_constructs 5041395444575316191

MojoGrimoire.Soundness.opExpr 18355375640371930995

MojoGrimoire.Soundness.opArg 8698109865781643113

MojoGrimoire.Soundness.opArgs 2076860604771470511

MojoGrimoire.Soundness.opArgs_eq_all 468040763316848318

MojoGrimoire.Soundness.opArg_not_transfer 16183299480818272216

MojoGrimoire.Soundness.opArg_of_expr 4670226569036056613

MojoGrimoire.Soundness.opExpr_of_scalar 1237458705859628353

MojoGrimoire.Soundness.opArgs_of_scalar 3672103117115047078

MojoGrimoire.Soundness.borrowParams 5801912582178939882

MojoGrimoire.Soundness.opActuals 13427332137356020485

MojoGrimoire.Soundness.opActuals_of_args 16378680218303959903

MojoGrimoire.Soundness.opActuals_nil 6423191587099506222

MojoGrimoire.Soundness.opActuals_cons 17693111114171688618
```
