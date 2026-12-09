import VersoManual
import MojoGrimoire.Soundness.StructFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of functions with struct parameters" =>

:::moduleDocs
:::

The fragment extends the fragment of list locals with structs passed by reference. A function may take `read` parameters of a struct type of the program that is not used by value. The fragment admits reads of an `Int` or a `Bool` field of such a parameter, through any number of fields, in scalar initializers, assignments, conditions, returns, expression statements, elements of list literals, and call and print arguments. An expression may read a scalar element of a list local, including as an element of a new list literal. A construction of a struct that is `@fieldwise_init`, declares no `__init__`, is not used by value and has fields of type `Int`, `Bool` or a struct, is an argument of a call, or of another construction. A struct parameter is named only as the variable of a field read: never as a variable, a callee or a declared or assigned name. The program's structs declare no destructor, and making destruction explicit leaves them as they are.

:::readable MojoGrimoire.Soundness.opListInit MojoGrimoire.Soundness.opStmt MojoGrimoire.Soundness.opBlock
*Definition: the statements of the fragment.* In a function whose list variables and struct parameters are given, a statement is one of the fragment of list locals whose expressions are expressions of this fragment, with list names appearing as the base of indexing or as the argument of the standard library's `len`. An expression of this fragment may also appear as a statement on its own. A declaration declares no name of a struct parameter, and a list declaration's elements are expressions too. An assignment assigns no struct parameter. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.opFun MojoGrimoire.Soundness.OpFunctions
*Definition: the fragment.* A function of the fragment takes scalar and struct parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables and struct parameters. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment.
:::

:::readable MojoGrimoire.Soundness.opStmt_expr MojoGrimoire.Soundness.opListInit_parts MojoGrimoire.Soundness.opStmt_decl MojoGrimoire.Soundness.opFun_parts
An expression on a line of its own is a statement of the fragment when the expression belongs to it and uses list names only where allowed. A declaration declares no struct parameter's name: a list variable from a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar expressions that use list names only where allowed, or a scalar that is no list variable, from a scalar expression of the fragment that uses list names only where allowed. A function of the fragment has scalar and struct parameters, none named like a list variable, no origin, a result `None`, `Int` or `Bool`, and a body of the fragment.
:::

:::readable MojoGrimoire.Soundness.opStmt_of_list MojoGrimoire.Soundness.opBlock_of_list MojoGrimoire.Soundness.ListFunctions.ops
A statement or a block of the fragment of list locals whose calls run no code of a struct is one of this fragment with no struct parameters, so every program of the fragment of list locals is a program of this fragment.
:::

```pins
MojoGrimoire.Soundness.opListInit 13351377961871182566

MojoGrimoire.Soundness.opStmt 17776474911911146478

MojoGrimoire.Soundness.opBlock 17958260902061676600

MojoGrimoire.Soundness.opFun 1920000479658699500

MojoGrimoire.Soundness.OpFunctions 11852718650257394873

MojoGrimoire.Soundness.opStmt_expr 16629092544608097585

MojoGrimoire.Soundness.opListInit_parts 4531893223170356658

MojoGrimoire.Soundness.opStmt_decl 5587984726258483634

MojoGrimoire.Soundness.opFun_parts 3309566376223855052

MojoGrimoire.Soundness.opStmt_of_list 7968926856123574623

MojoGrimoire.Soundness.opBlock_of_list 11163520518966345874

MojoGrimoire.Soundness.ListFunctions.ops 5309052667208515297
```
