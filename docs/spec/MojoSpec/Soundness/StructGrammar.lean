import VersoManual
import MojoGrimoire.Soundness.StructGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions with struct parameters" =>

:::moduleDocs (fingerprint := "4609959404214856528")
:::

The expressions of functions that take `read` struct parameters are the scalar expressions, whose calls run no code of a struct, and two more forms. A read of an `Int` or a `Bool` field of a struct parameter, through any number of fields, goes wherever a scalar operand goes. A construction of a struct that is `@fieldwise_init`, declares no `__init__` and is not used by value is the argument of a call, or of another construction. A struct parameter is named only as the variable of a field read, never as a variable or a callee.

:::readable MojoGrimoire.Soundness.constructs MojoGrimoire.Soundness.structParam (fingerprint := "4446857005380314010")
*Definition: constructions and struct parameters.* A call constructs a struct when it names a struct of the program that is `@fieldwise_init`, declares no `__init__` and is not used by value, and names no method. A struct parameter is a `read` parameter of such a struct type of the program that is not used by value.
:::

:::readable MojoGrimoire.Soundness.fieldRead (fingerprint := "13607380642233546392")
*Definition: a field read.* A place of fields whose variable is a struct parameter and whose type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.fieldExpr MojoGrimoire.Soundness.fieldArg MojoGrimoire.Soundness.fieldArgs MojoGrimoire.Soundness.fieldArgs_eq_all (fingerprint := "11715391702703693329")
*Definition: expressions and arguments.* An expression is a literal, a variable other than a struct parameter, a field read, a call of a function whose arguments are arguments, or an operator on expressions. An argument is an expression or a construction whose arguments are arguments. No callee is named like a struct parameter.
:::

:::readable MojoGrimoire.Soundness.fieldArg_of_expr MojoGrimoire.Soundness.fieldExpr_of_scalar MojoGrimoire.Soundness.fieldArgs_of_scalar (fingerprint := "7963139770123727696")
Every expression is an argument. In a function with no struct parameter, every scalar expression whose calls run no code of a struct is an expression, and every list of such expressions a list of arguments.
:::
