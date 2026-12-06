import VersoManual
import MojoGrimoire.Soundness.ListFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The fragment of list locals" =>

:::moduleDocs (fingerprint := "78067847911526728")
:::

The fragment extends the programs of scalar functions with locals of type `List[Int]` and `List[Bool]`, each declared from a literal of scalar elements or `List[u]()`, and read through `len`. A function's list variables are the names that its list declarations declare. No parameter, scalar declaration or assignment target has such a name, and an expression names one only as the one argument of `len`. A program whose functions declare list locals declares no function named `len`.

:::readable MojoGrimoire.Soundness.avoids MojoGrimoire.Soundness.avoidsList MojoGrimoire.Soundness.avoidsList_eq_all MojoGrimoire.Soundness.avoids_nil (fingerprint := "5655680169732500470")
*Definition: an expression avoids the list variables.* A variable avoids them unless they name it; a call of `len` with one argument that is a variable avoids them, and any other call avoids them when each argument does; an operator, its operands; and a literal, its elements. Every other expression avoids them. A list of expressions avoids them when each does, and with no list variables every expression avoids them.
:::

:::readable MojoGrimoire.Soundness.listInit (fingerprint := "1194333271894338615")
*Definition: the initializer of a list declaration.* A list declaration of the type `List[u]`, with `u` an `Int` or a `Bool`, is initialized by a literal of that type, empty for `List[u]()`, whose elements are scalar expressions.
:::

:::readable MojoGrimoire.Soundness.listStmt MojoGrimoire.Soundness.listBlock (fingerprint := "5819362478675880167")
*Definition: the statements of the fragment.* In a function whose list variables are a given list of names, a statement is a statement of the scalar fragment whose expressions avoid the list variables and whose declared or assigned variable is none of them, or the declaration of a list variable from its initializer, whose elements avoid the list variables. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.listNames MojoGrimoire.Soundness.listNamesBlock (fingerprint := "7297755296678932713")
*Definition: the list variables of a body.* They are the names that its declarations of a list type declare, in its nested blocks too.
:::

:::readable MojoGrimoire.Soundness.listFun MojoGrimoire.Soundness.ListFunctions (fingerprint := "12744104182889983424")
*Definition: the fragment.* A function of the fragment takes scalar parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables. A program of the fragment declares no struct, every one of its functions is of the fragment, and when one of them declares a list local, it declares no function named `len`.
:::

:::readable MojoGrimoire.Soundness.listFun_parts MojoGrimoire.Soundness.listStmt_expr MojoGrimoire.Soundness.listInit_parts MojoGrimoire.Soundness.avoids_list (fingerprint := "9058478200643396759")
A function of the fragment has scalar parameters, none named like a list variable, no origin and a body of the fragment. An expression statement of the fragment is a call that avoids the list variables. A list declaration's initializer is a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar elements, and the elements of a literal that avoids the list variables avoid them.
:::

:::readable MojoGrimoire.Soundness.listStmt_of_scalar MojoGrimoire.Soundness.listBlock_of_scalar MojoGrimoire.Soundness.ScalarFunctions.lists (fingerprint := "3961090503681094120")
A statement or a block of the scalar fragment is one of this fragment with no list variables, and declares none, so every program of scalar functions is a program of this fragment.
:::
