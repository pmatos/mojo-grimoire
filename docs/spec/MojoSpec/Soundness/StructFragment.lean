import VersoManual
import MojoGrimoire.Soundness.StructFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of functions with struct parameters" =>

:::moduleDocs
:::

The fragment extends the first version of the fragment of list locals with structs passed by reference. A function may take `read` parameters of a struct type of the program that is not used by value. The fragment admits reads of an `Int` or a `Bool` field of such a parameter, through any number of fields, in scalar initializers, assignments, conditions, returns, expression statements, elements of list literals, and call and print arguments. An expression may read a scalar element of a list local, including as an element of a new list literal. A list local of `Int`s or `Bool`s may also change: it may be declared without a value, assigned a list literal of `Int`s or `Bool`s, have one element assigned by `xs[i] = e`, have an element added by `xs.append(e)`, or have one taken out by `xs.pop()` or `xs.pop(i)`, as a statement or as the whole initializer or assigned value of a scalar local. Every operand of such a change is a scalar expression of the fragment. A construction of a struct that is `@fieldwise_init`, declares no `__init__`, is not used by value and has fields of type `Int`, `Bool` or a struct, is an argument of a call, or of another construction. An explicit construction can appear in the same positions if its struct is passed by reference and its initializer meets the body and parameter rules. A function can pass a struct parameter or one of its struct fields to a read-only struct parameter of another call. The same place can be passed more than once. A struct parameter's name cannot be a callee, a declared name or an assignment target. A function may also bind a reference, `ref r = y`, to a variable that is neither a list local nor a struct parameter, read an `Int` or a `Bool` through it wherever it may read a scalar variable, pass it to a `mut` parameter as it may pass a variable, and write a scalar expression through it, `r = e`. The program's structs declare no destructor, and making destruction explicit leaves them as they are.

:::readable MojoGrimoire.Soundness.opListInit MojoGrimoire.Soundness.opListLiteralValue MojoGrimoire.Soundness.opBlankListDecl MojoGrimoire.Soundness.opListLiteralValue_parts MojoGrimoire.Soundness.opBlankListDecl_parts MojoGrimoire.Soundness.opListInit_parts
A list declaration may leave a scalar list blank or initialize it with a literal of the declared type. A whole-list assignment also accepts a literal of scalar elements.
:::

:::readable MojoGrimoire.Soundness.opListPop MojoGrimoire.Soundness.opListMutation MojoGrimoire.Soundness.opListPop_args MojoGrimoire.Soundness.opListMutation_args
A list change on a line of its own appends one scalar operand to a list local, or pops from it with no argument or with one scalar index. The list is a list local, never a struct parameter. A pop may also provide the entire initializer or assigned value of a scalar local.
:::

:::readable MojoGrimoire.Soundness.opStmt MojoGrimoire.Soundness.opBlock MojoGrimoire.Soundness.opStmt_decl MojoGrimoire.Soundness.opStmt_expr
*Definition: the statements of the fragment.* A statement is `pass`, a `return` with or without a scalar operand, a `print` of scalar operands and string literals in any order, an `if` or a `while` on a scalar condition with blocks of the fragment, an expression statement, a declaration, a `ref` binding or an assignment. A `ref` binding `ref r = y` binds a name of the function's references to a variable, and neither names a list variable or a struct parameter. No declaration binds a reference name. An operand may read a reference and pass it to a `mut` parameter, and a reference may be assigned a scalar expression, which writes through it. An expression statement is a scalar expression or a list change. A declaration of a list local declares a list of `Int`s or `Bool`s, blank or from a literal of its type; any other declaration declares an `Int` or a `Bool`, with no initializer, a scalar expression or a `pop`. A whole list local may be assigned a scalar expression or a list literal of `Int`s or `Bool`s, a reference a scalar expression, any other variable a scalar expression or a `pop`, and an element of a list local a scalar expression at a scalar index. Every operand names a list local only as the base of an element read or as the argument of `len`. No declaration or assignment binds a struct parameter. A block sequences statements under the same grammar.
:::

:::readable MojoGrimoire.Soundness.opStmt_decl_notRef MojoGrimoire.Soundness.opStmt_refDecl
A declaration of the fragment binds no reference name. A `ref` binding of the fragment binds a reference name, which names neither a list variable nor a struct parameter, to a variable that names neither.
:::

:::readable MojoGrimoire.Soundness.opFun MojoGrimoire.Soundness.OpFunctions
*Definition: the fragment.* A function of the fragment takes scalar and struct parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables and struct parameters. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment. No parameter is named like one of the function's references.
:::

:::readable MojoGrimoire.Soundness.opFun_parts
A function of the fragment has scalar and struct parameters, none named like a list local, no reference origin, a scalar or `None` result and a body of the fragment.
:::

:::readable MojoGrimoire.Soundness.opFun_refs
No parameter of a function of the fragment is named like one of its references.
:::

:::readable MojoGrimoire.Soundness.refNames_of_op MojoGrimoire.Soundness.refNamesBlock_of_op
A statement or a block of the fragment with no reference names binds no reference.
:::

:::readable MojoGrimoire.Soundness.opStmt_of_list MojoGrimoire.Soundness.opBlock_of_list MojoGrimoire.Soundness.ListFunctions.v1.ops
A statement or a block of the first version of the fragment of list locals whose calls run no code of a struct is one of this fragment with no references and no struct parameters, so every program of the first version of the fragment of list locals is a program of this fragment.
:::

```pins
MojoGrimoire.Soundness.opListInit 3259605419446285047

MojoGrimoire.Soundness.opListLiteralValue 11135966752499755716

MojoGrimoire.Soundness.opBlankListDecl 1754696796702761314

MojoGrimoire.Soundness.opListLiteralValue_parts 8133375565345148804

MojoGrimoire.Soundness.opBlankListDecl_parts 11617410079420371860

MojoGrimoire.Soundness.opListInit_parts 10576853239969631583

MojoGrimoire.Soundness.opListPop 16774821565361833806

MojoGrimoire.Soundness.opListMutation 7648701723907788752

MojoGrimoire.Soundness.opListPop_args 12982655870160747336

MojoGrimoire.Soundness.opListMutation_args 13817603714644250762

MojoGrimoire.Soundness.opStmt 17162553684671524185

MojoGrimoire.Soundness.opBlock 543573531201485521

MojoGrimoire.Soundness.opStmt_decl 6226668863815652652

MojoGrimoire.Soundness.opStmt_expr 2295718038374440649

MojoGrimoire.Soundness.opStmt_decl_notRef 4071369985435372742

MojoGrimoire.Soundness.opStmt_refDecl 13783389173580586407

MojoGrimoire.Soundness.opFun 18072289469339117997

MojoGrimoire.Soundness.OpFunctions 11852718650257394873

MojoGrimoire.Soundness.opFun_parts 9930105972337732140

MojoGrimoire.Soundness.opFun_refs 3459225871968705242

MojoGrimoire.Soundness.refNames_of_op 7421117600323570173

MojoGrimoire.Soundness.refNamesBlock_of_op 12525900038754320323

MojoGrimoire.Soundness.opStmt_of_list 10368835714702073869

MojoGrimoire.Soundness.opBlock_of_list 9610242411438805190

MojoGrimoire.Soundness.ListFunctions.v1.ops 16080707408404212930
```
