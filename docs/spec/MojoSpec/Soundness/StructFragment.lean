import VersoManual
import MojoGrimoire.Soundness.StructFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of functions with struct parameters" =>

:::moduleDocs (fingerprint := "2626446127062654807")
:::

The fragment extends the fragment of list locals with structs passed by reference. A function may take `read` parameters of a struct type of the program that is not used by value. The fragment admits reads of an `Int` or a `Bool` field of such a parameter, through any number of fields, in scalar initializers, assignments, conditions, returns, expression statements, elements of list literals, and call and print arguments. An expression may read a scalar element of a list local, including as an element of a new list literal. A list local of `Int`s or `Bool`s may also change: it may be declared without a value, assigned a list literal of `Int`s or `Bool`s, have one element assigned by `xs[i] = e`, have an element added by `xs.append(e)`, or have one taken out by `xs.pop()` or `xs.pop(i)`, as a statement or as the whole initializer or assigned value of a scalar local. Every operand of such a change is a scalar expression of the fragment. A construction of a struct that is `@fieldwise_init`, declares no `__init__`, is not used by value and has fields of type `Int`, `Bool` or a struct, is an argument of a call, or of another construction. A struct parameter is named only as the variable of a field read: never as a variable, a callee or a declared or assigned name. The program's structs declare no destructor, and making destruction explicit leaves them as they are.

:::readable MojoGrimoire.Soundness.opListInit MojoGrimoire.Soundness.opListLiteralValue MojoGrimoire.Soundness.opBlankListDecl MojoGrimoire.Soundness.opListLiteralValue_parts MojoGrimoire.Soundness.opBlankListDecl_parts MojoGrimoire.Soundness.opListInit_parts (fingerprint := "3449728702840542198")
A list declaration may leave a scalar list blank or initialize it with a literal of the declared type. A whole-list assignment also accepts a literal of scalar elements.
:::

:::readable MojoGrimoire.Soundness.opListPop MojoGrimoire.Soundness.opListMutation MojoGrimoire.Soundness.opListPop_args MojoGrimoire.Soundness.opListMutation_args (fingerprint := "8755757494829928793")
A list change on a line of its own appends one scalar operand to a list local, or pops from it with no argument or with one scalar index. The list is a list local, never a struct parameter. A pop may also provide the entire initializer or assigned value of a scalar local.
:::

:::readable MojoGrimoire.Soundness.opStmt MojoGrimoire.Soundness.opBlock MojoGrimoire.Soundness.opStmt_decl MojoGrimoire.Soundness.opStmt_expr (fingerprint := "15187191378653527721")
*Definition: the statements of the fragment.* A statement is `pass`, a `return` with or without a scalar operand, a `print` of scalar operands, an `if` or a `while` on a scalar condition with blocks of the fragment, an expression statement, a declaration or an assignment. An expression statement is a scalar expression or a list change. A declaration of a list local declares a list of `Int`s or `Bool`s, blank or from a literal of its type; any other declaration declares an `Int` or a `Bool`, with no initializer, a scalar expression or a `pop`. A whole list local may be assigned a scalar expression or a list literal of `Int`s or `Bool`s, any other variable a scalar expression or a `pop`, and an element of a list local a scalar expression at a scalar index. Every operand names a list local only as the base of an element read or as the argument of `len`. No declaration or assignment binds a struct parameter. A block sequences statements under the same grammar.
:::

:::readable MojoGrimoire.Soundness.opFun MojoGrimoire.Soundness.OpFunctions (fingerprint := "3958481818371441238")
*Definition: the fragment.* A function of the fragment takes scalar and struct parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables and struct parameters. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment.
:::

:::readable MojoGrimoire.Soundness.opFun_parts (fingerprint := "3309566376223855052")
A function of the fragment has scalar and struct parameters, none named like a list local, no reference origin, a scalar or `None` result and a body of the fragment.
:::

:::readable MojoGrimoire.Soundness.opStmt_of_list MojoGrimoire.Soundness.opBlock_of_list MojoGrimoire.Soundness.ListFunctions.ops (fingerprint := "15897209657375505760")
A statement or a block of the fragment of list locals whose calls run no code of a struct is one of this fragment with no struct parameters, so every program of the fragment of list locals is a program of this fragment.
:::
