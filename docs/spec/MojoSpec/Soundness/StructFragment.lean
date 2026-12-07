import VersoManual
import MojoGrimoire.Soundness.StructFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of functions with struct parameters" =>

:::moduleDocs (fingerprint := "14072162295473013223")
:::

The fragment extends the fragment of list locals with structs passed by reference. A function may take `read` parameters of a struct type of the program that is not used by value. A read of an `Int` or a `Bool` field of such a parameter, through any number of fields, goes wherever a scalar operand goes. A construction of a struct that is `@fieldwise_init`, declares no `__init__`, is not used by value and has fields of type `Int`, `Bool` or a struct, is an argument of a call, or of another construction. A struct parameter is named only as the variable of a field read: never as a variable, a callee or a declared or assigned name. The program's structs declare no destructor, and making destruction explicit leaves them as they are.

:::readable MojoGrimoire.Soundness.constructs MojoGrimoire.Soundness.constructs_free MojoGrimoire.Soundness.constructs_len MojoGrimoire.Soundness.calleeMethod_constructs (fingerprint := "2875475710358459537")
*Definition: a construction.* A call constructs a struct when its callee names no method and is not `len`, and names a struct of the program that is `@fieldwise_init`, declares no `__init__`, is not used by value, and whose fields are `Int`s, `Bool`s or structs. A function that runs no code of a struct is no construction, no construction is named `len`, and no construction names a method.
:::

:::readable MojoGrimoire.Soundness.structParam MojoGrimoire.Soundness.structParams MojoGrimoire.Soundness.structParam_ty MojoGrimoire.Soundness.structParam_scalar MojoGrimoire.Soundness.structParams_scalar (fingerprint := "7656348649148353708")
*Definition: a struct parameter.* A `read` parameter of a struct type of the program that is not used by value. The struct parameters of a function are its parameters of that kind, each with its type. A struct parameter has a struct type; a scalar parameter is none, so a function of scalar parameters has no struct parameter.
:::

:::readable MojoGrimoire.Soundness.placeRoot MojoGrimoire.Soundness.pathTy MojoGrimoire.Soundness.fieldRead (fingerprint := "15479359091365078045")
*Definition: a field read.* A place of fields starts from a variable, and its type, when the variable has a type, is the type of its last field, each field declared by the struct of the type before it. A field read is a place of at least one field whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.fieldExpr MojoGrimoire.Soundness.fieldArg MojoGrimoire.Soundness.fieldArgs MojoGrimoire.Soundness.fieldArgs_eq_all (fingerprint := "11715391702703693329")
*Definition: expressions and arguments.* An expression is a literal, a variable that is no struct parameter, a field read, a call of a function that runs no code of a struct, or of the standard library's `len`, whose arguments are arguments, or an operator on expressions. An argument is an expression, or a construction whose arguments are arguments. No callee is named like a struct parameter. A list of arguments is one whose every element is an argument.
:::

:::readable MojoGrimoire.Soundness.fieldArg_of_expr MojoGrimoire.Soundness.fieldExpr_of_scalar MojoGrimoire.Soundness.fieldArgs_of_scalar (fingerprint := "7963139770123727696")
Every expression is an argument. With no struct parameters, every scalar expression whose calls run no code of a struct is an expression, and every list of them a list of arguments.
:::

:::readable MojoGrimoire.Soundness.initElems MojoGrimoire.Soundness.structStmt MojoGrimoire.Soundness.structBlock (fingerprint := "8021844312798899959")
*Definition: the statements of the fragment.* In a function whose list variables and struct parameters are given, a statement is one of the fragment of list locals whose expressions are expressions of this fragment, none naming a list variable but as the argument of `len`. A declaration declares no name of a struct parameter, and a list declaration's elements are expressions too. An assignment assigns no struct parameter. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.structFun MojoGrimoire.Soundness.StructFunctions (fingerprint := "1525146407955349512")
*Definition: the fragment.* A function of the fragment takes scalar and struct parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables and struct parameters. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment.
:::

:::readable MojoGrimoire.Soundness.structStmt_expr MojoGrimoire.Soundness.structStmt_decl MojoGrimoire.Soundness.structFun_parts (fingerprint := "13270400982168430526")
An expression statement of the fragment is a call that is an expression and avoids the list variables. A declaration declares no struct parameter's name: a list variable from a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar elements that are expressions, avoid the list variables and run no code of a struct, or a scalar that is no list variable, from an expression that avoids them. A function of the fragment has scalar and struct parameters, none named like a list variable, no origin, a result `None`, `Int` or `Bool`, and a body of the fragment.
:::

:::readable MojoGrimoire.Soundness.structStmt_of_list MojoGrimoire.Soundness.structBlock_of_list MojoGrimoire.Soundness.ListFunctions.structs (fingerprint := "6749454163714131595")
A statement or a block of the fragment of list locals whose calls run no code of a struct is one of this fragment with no struct parameters, so every program of the fragment of list locals is a program of this fragment.
:::
