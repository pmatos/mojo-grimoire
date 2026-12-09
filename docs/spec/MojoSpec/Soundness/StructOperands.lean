import VersoManual
import MojoGrimoire.Soundness.StructOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operands, fields, and struct constructions" =>

:::moduleDocs (fingerprint := "16722294521142550748")
:::

A scalar operand can be a list element, a field of a struct parameter, or an ordinary scalar expression. Struct construction is restricted to call arguments.

:::readable MojoGrimoire.Soundness.constructs MojoGrimoire.Soundness.constructs_free MojoGrimoire.Soundness.constructs_len MojoGrimoire.Soundness.calleeMethod_constructs (fingerprint := "2875475710358459537")
*Definition: a construction.* A call constructs a struct when its callee names no method and is not `len`, and names a struct of the program that is `@fieldwise_init`, declares no `__init__`, is not used by value, and whose fields are `Int`s, `Bool`s or structs. A function that runs no code of a struct is no construction, no construction is named `len`, and no construction names a method.
:::

:::readable MojoGrimoire.Soundness.structParam MojoGrimoire.Soundness.structParams MojoGrimoire.Soundness.structParam_ty MojoGrimoire.Soundness.structParam_scalar MojoGrimoire.Soundness.structParams_scalar (fingerprint := "7656348649148353708")
*Definition: a struct parameter.* A `read` parameter of a struct type of the program that is not used by value. The struct parameters of a function are its parameters of that kind, each with its type. A struct parameter has a struct type; a scalar parameter is none, so a function of scalar parameters has no struct parameter.
:::

:::readable MojoGrimoire.Soundness.placeRoot MojoGrimoire.Soundness.pathTy MojoGrimoire.Soundness.fieldRead (fingerprint := "15479359091365078045")
*Definition: a field read.* A place of fields starts from a variable, and its type, when the variable has a type, is the type of its last field, each field declared by the struct of the type before it. A field read is a place of at least one field whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.opExpr MojoGrimoire.Soundness.opArg MojoGrimoire.Soundness.opArgs MojoGrimoire.Soundness.opArgs_eq_all MojoGrimoire.Soundness.opArg_not_transfer (fingerprint := "6530126627856093802")
*Definition: expressions and arguments.* An expression is a literal, a variable that is no struct parameter, a field read, a list element read with a scalar index, a call of a function that runs no code of a struct, or of the standard library's `len`, whose arguments are arguments, or an operator on expressions. An argument is an expression, or a construction whose arguments are arguments. No callee is named like a struct parameter. A list of arguments is one whose every element is an argument, and
a transfer $`q\,\hat{}` is no argument.
:::

:::readable MojoGrimoire.Soundness.opArg_of_expr MojoGrimoire.Soundness.opExpr_of_scalar MojoGrimoire.Soundness.opArgs_of_scalar (fingerprint := "14349053833513964906")
Every expression is an argument. With no struct parameters, every scalar expression whose calls run no code of a struct is an expression, and every list of them a list of arguments.
:::
