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
*Definition: a construction.* A call constructs a struct when its callee names no method and is not `len`, and names a struct of the program that is `@fieldwise_init`, declares no `__init__`, is not used by value, and whose fields are `Int`s, `Bool`s or structs. A function that runs no code of a struct is no construction, no construction is named `len`, and no construction names a method.
:::

:::readable MojoGrimoire.Soundness.structParam MojoGrimoire.Soundness.structParams MojoGrimoire.Soundness.structParam_ty MojoGrimoire.Soundness.structParam_scalar MojoGrimoire.Soundness.structParams_scalar
*Definition: a struct parameter.* A `read` parameter of a struct type of the program that is not used by value. The struct parameters of a function are its parameters of that kind, each with its type. A struct parameter has a struct type; a scalar parameter is none, so a function of scalar parameters has no struct parameter.
:::

:::readable MojoGrimoire.Soundness.placeRoot MojoGrimoire.Soundness.pathTy MojoGrimoire.Soundness.fieldRead
*Definition: a field read.* A place of fields starts from a variable, and its type, when the variable has a type, is the type of its last field, each field declared by the struct of the type before it. A field read is a place of at least one field whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.opExpr MojoGrimoire.Soundness.opArg MojoGrimoire.Soundness.opArgs MojoGrimoire.Soundness.opActuals MojoGrimoire.Soundness.opArgs_eq_all MojoGrimoire.Soundness.opArg_not_transfer
*Definition: expressions and arguments.* An expression is an integer or Boolean literal, a variable that is no struct parameter, a field read, a list element read with a scalar index, a call of a function that runs no code of a struct, or of the standard library's `len`, whose arguments are arguments, or an operator on expressions. An argument is an expression, or a construction whose arguments are arguments. No callee is named like a struct parameter. A list of arguments is one whose every element is an argument, and
a transfer $`q\,\hat{}` is no argument.
:::

:::readable MojoGrimoire.Soundness.forwardPlace MojoGrimoire.Soundness.borrowParams MojoGrimoire.Soundness.opActuals_of_args MojoGrimoire.Soundness.opActuals_nil MojoGrimoire.Soundness.opActuals_cons
A function can also receive a read-only struct parameter or one of its struct fields by reference. In `f(p, p)` both arguments can refer to the same struct. In `f(o.inner)` the argument refers to a field. Each such argument requires a corresponding read-only struct parameter. Ordinary arguments remain available at any position. A built-in or a fieldwise construction has no parameter for forwarding.
:::

:::readable MojoGrimoire.Soundness.opPrintExpr MojoGrimoire.Soundness.opPrintExpr_iff
*Definition of a print argument.* In a print statement, each argument may be a scalar expression or a string literal. The literal must be a whole argument.
:::

:::readable MojoGrimoire.Soundness.opArg_of_expr MojoGrimoire.Soundness.opExpr_of_scalar MojoGrimoire.Soundness.opArgs_of_scalar
Every expression is an argument. With no struct parameters, every scalar expression whose calls run no code of a struct is an expression, and every list of them a list of arguments.
:::

```pins
MojoGrimoire.Soundness.opPrintExpr 5432808802664557695

MojoGrimoire.Soundness.opPrintExpr_iff 4810175682621305911

MojoGrimoire.Soundness.constructs 5504169696003029217

MojoGrimoire.Soundness.constructs_free 6323724018371747520

MojoGrimoire.Soundness.constructs_len 10941477080560850700

MojoGrimoire.Soundness.calleeMethod_constructs 5041395444575316191

MojoGrimoire.Soundness.structParam 13377624480293039870

MojoGrimoire.Soundness.structParams 13232759934972907074

MojoGrimoire.Soundness.structParam_ty 12767146338011573960

MojoGrimoire.Soundness.structParam_scalar 2153943427357446888

MojoGrimoire.Soundness.structParams_scalar 4779308214843398896

MojoGrimoire.Soundness.placeRoot 17825292538916358657

MojoGrimoire.Soundness.pathTy 1733252322705926320

MojoGrimoire.Soundness.fieldRead 12298760021301331776

MojoGrimoire.Soundness.opExpr 4750971566313991715

MojoGrimoire.Soundness.opArg 9826005981353744813

MojoGrimoire.Soundness.opArgs 12356689292635752641

MojoGrimoire.Soundness.opArgs_eq_all 468040763316848318

MojoGrimoire.Soundness.opArg_not_transfer 16183299480818272216

MojoGrimoire.Soundness.opArg_of_expr 4670226569036056613

MojoGrimoire.Soundness.opExpr_of_scalar 1237458705859628353

MojoGrimoire.Soundness.opArgs_of_scalar 3672103117115047078

MojoGrimoire.Soundness.forwardPlace 18232152811644529082

MojoGrimoire.Soundness.borrowParams 8599237638539450341

MojoGrimoire.Soundness.opActuals 13427332137356020485

MojoGrimoire.Soundness.opActuals_of_args 16378680218303959903

MojoGrimoire.Soundness.opActuals_nil 6423191587099506222

MojoGrimoire.Soundness.opActuals_cons 17693111114171688618
```
