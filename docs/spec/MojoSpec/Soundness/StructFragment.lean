import VersoManual
import MojoGrimoire.Soundness.StructFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of functions with struct parameters" =>

:::moduleDocs (fingerprint := "15246408043902046197")
:::

The fragment extends the fragment of list locals with structs passed by reference. A function may take `read` parameters of a struct type of the program that is not used by value. The fragment admits reads of an `Int` or a `Bool` field of such a parameter, through any number of fields, in scalar initializers, assignments, conditions, returns, expression statements, and call and print arguments. List-literal elements follow the scalar grammar for list locals. A construction of a struct that is `@fieldwise_init`, declares no `__init__`, is not used by value and has fields of type `Int`, `Bool` or a struct, is an argument of a call, or of another construction. A struct parameter is named only as the variable of a field read: never as a variable, a callee or a declared or assigned name. The program's structs declare no destructor, and making destruction explicit leaves them as they are.

:::readable MojoGrimoire.Soundness.constructs MojoGrimoire.Soundness.constructs_free MojoGrimoire.Soundness.constructs_len MojoGrimoire.Soundness.calleeMethod_constructs (fingerprint := "2875475710358459537")
*Definition: a construction.* A call constructs a struct when its callee names no method and is not `len`, and names a struct of the program that is `@fieldwise_init`, declares no `__init__`, is not used by value, and whose fields are `Int`s, `Bool`s or structs. A function that runs no code of a struct is no construction, no construction is named `len`, and no construction names a method.
:::

:::readable MojoGrimoire.Soundness.structParam MojoGrimoire.Soundness.structParams MojoGrimoire.Soundness.structParam_ty MojoGrimoire.Soundness.structParam_scalar MojoGrimoire.Soundness.structParams_scalar (fingerprint := "7656348649148353708")
*Definition: a struct parameter.* A `read` parameter of a struct type of the program that is not used by value. The struct parameters of a function are its parameters of that kind, each with its type. A struct parameter has a struct type; a scalar parameter is none, so a function of scalar parameters has no struct parameter.
:::

:::readable MojoGrimoire.Soundness.placeRoot MojoGrimoire.Soundness.pathTy MojoGrimoire.Soundness.fieldRead (fingerprint := "15479359091365078045")
*Definition: a field read.* A place of fields starts from a variable, and its type, when the variable has a type, is the type of its last field, each field declared by the struct of the type before it. A field read is a place of at least one field whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.opExpr MojoGrimoire.Soundness.opArg MojoGrimoire.Soundness.opArgs MojoGrimoire.Soundness.opArgs_eq_all MojoGrimoire.Soundness.opArg_not_transfer (fingerprint := "14204361803788285160")
*Definition: expressions and arguments.* An expression is a literal, a variable that is no struct parameter, a field read, a call of a function that runs no code of a struct, or of the standard library's `len`, whose arguments are arguments, or an operator on expressions. An argument is an expression, or a construction whose arguments are arguments. No callee is named like a struct parameter. A list of arguments is one whose every element is an argument, and
a transfer $`q\,\hat{}` is no argument.
:::

:::readable MojoGrimoire.Soundness.opArg_of_expr MojoGrimoire.Soundness.opExpr_of_scalar MojoGrimoire.Soundness.opArgs_of_scalar (fingerprint := "14349053833513964906")
Every expression is an argument. With no struct parameters, every scalar expression whose calls run no code of a struct is an expression, and every list of them a list of arguments.
:::

:::readable MojoGrimoire.Soundness.initElems MojoGrimoire.Soundness.opStmt MojoGrimoire.Soundness.opBlock (fingerprint := "8985124706761801716")
*Definition: the statements of the fragment.* In a function whose list variables and struct parameters are given, a statement is one of the fragment of list locals whose expressions are expressions of this fragment, none naming a list variable but as the argument of `len`. An expression of this fragment may also appear as a statement on its own. A declaration declares no name of a struct parameter, and a list declaration's elements are expressions too. An assignment assigns no struct parameter. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.opFun MojoGrimoire.Soundness.OpFunctions (fingerprint := "3958481818371441238")
*Definition: the fragment.* A function of the fragment takes scalar and struct parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables and struct parameters. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment.
:::

:::readable MojoGrimoire.Soundness.opStmt_expr MojoGrimoire.Soundness.opStmt_decl MojoGrimoire.Soundness.opFun_parts (fingerprint := "5842271084813475129")
An expression on a line of its own is a statement of the fragment when the expression belongs to it and avoids the list variables. A declaration declares no struct parameter's name: a list variable from a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar elements that are expressions, avoid the list variables and run no code of a struct, or a scalar that is no list variable, from an expression that avoids them. A function of the fragment has scalar and struct parameters, none named like a list variable, no origin, a result `None`, `Int` or `Bool`, and a body of the fragment.
:::

:::readable MojoGrimoire.Soundness.opStmt_of_list MojoGrimoire.Soundness.opBlock_of_list MojoGrimoire.Soundness.ListFunctions.ops (fingerprint := "15897209657375505760")
A statement or a block of the fragment of list locals whose calls run no code of a struct is one of this fragment with no struct parameters, so every program of the fragment of list locals is a program of this fragment.
:::
