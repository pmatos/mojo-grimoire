import VersoManual
import MojoGrimoire.Soundness.ListFragment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The first version of the fragment of list locals" =>

:::moduleDocs
:::

The first version of the fragment of list locals extends the programs of scalar functions with locals of type `List[Int]` and `List[Bool]`, each declared from a literal of scalar elements or `List[u]()`, and read through `len`. A function's list variables are the names that its list declarations declare. No parameter or scalar declaration has such a name, and an expression names one only as the one argument of the standard library's `len`, which a call of `len` runs when the program declares no function of that name. The program may declare structs as a program of scalar functions may, and no call in a function body, nor in an element of a list literal, runs their code.

:::readable MojoGrimoire.Soundness.avoids MojoGrimoire.Soundness.avoidsList MojoGrimoire.Soundness.avoidsList_eq_all MojoGrimoire.Soundness.avoids_nil
*Definition: an expression avoids the list variables.* A variable avoids them unless they name it. A call of `len` with one argument that is a variable avoids them when the program declares no function named `len`, and any other call avoids them when each argument does; an operator, its operands; and a literal, its elements. An integer or Boolean literal avoids them, and so does every other expression, such as `xs[0]` or `xs^`, whatever it names: the fragment's statements hold none of those. A list of expressions avoids them when each does, and with no list variables every expression avoids them.
:::

:::readable MojoGrimoire.Soundness.listInit
*Definition: the initializer of a list declaration.* A list declaration of the type `List[u]`, with `u` an `Int` or a `Bool`, is initialized by a literal of that type, empty for `List[u]()`, whose elements are scalar expressions none of whose calls runs code of a struct.
:::

:::readable MojoGrimoire.Soundness.listStmt MojoGrimoire.Soundness.listBlock
*Definition: the statements of the fragment.* In a function whose list variables are a given list of names, a statement is a statement of the scalar fragment whose expressions avoid the list variables and whose declared variable is none of them, or the declaration of a list variable from its initializer, whose elements avoid the list variables. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.listNames MojoGrimoire.Soundness.listNamesBlock
*Definition: the list variables of a body.* They are the names that its declarations of a list type declare, in its nested blocks too.
:::

:::readable MojoGrimoire.Soundness.listFun MojoGrimoire.Soundness.ListFunctions.v1
*Definition: the first version of the fragment.* A function of the fragment takes scalar parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment and runs no code of a struct in its calls.
:::

:::readable MojoGrimoire.Soundness.listFun_parts MojoGrimoire.Soundness.listInit_parts MojoGrimoire.Soundness.avoids_list
A function of the fragment has scalar parameters, none named like a list variable, no origin and a body of the fragment. A list declaration's initializer is a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar elements none of whose calls runs code of a struct, and the elements of a literal that avoids the list variables avoid them.
:::

:::readable MojoGrimoire.Soundness.listStmt_of_scalar MojoGrimoire.Soundness.listBlock_of_scalar MojoGrimoire.Soundness.ScalarFunctions.lists
A statement or a block of the scalar fragment is one of this fragment with no list variables, and declares none, so every program of scalar functions is a program of the first version of the fragment.
:::

```pins
MojoGrimoire.Soundness.avoids 3310216697207698023

MojoGrimoire.Soundness.avoidsList 6736268427956211115

MojoGrimoire.Soundness.avoidsList_eq_all 11440273743164629694

MojoGrimoire.Soundness.avoids_nil 14266757255485300564

MojoGrimoire.Soundness.listInit 14075525540619210672

MojoGrimoire.Soundness.listStmt 18328566236853874579

MojoGrimoire.Soundness.listBlock 8379612630095411222

MojoGrimoire.Soundness.listNames 14866934848393458515

MojoGrimoire.Soundness.listNamesBlock 7274955604325013759

MojoGrimoire.Soundness.listFun 3513744922820769134

MojoGrimoire.Soundness.ListFunctions.v1 3410951278977001258

MojoGrimoire.Soundness.listFun_parts 5828221361512309221

MojoGrimoire.Soundness.listInit_parts 16399892696983996021

MojoGrimoire.Soundness.avoids_list 131597877304676904

MojoGrimoire.Soundness.listStmt_of_scalar 10730376763820484504

MojoGrimoire.Soundness.listBlock_of_scalar 14067684953856582453

MojoGrimoire.Soundness.ScalarFunctions.lists 3624490205531436303
```
