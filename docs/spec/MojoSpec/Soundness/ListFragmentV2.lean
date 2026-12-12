import VersoManual
import MojoGrimoire.Soundness.ListFragmentV2
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading and changing the elements of a list local" =>

:::moduleDocs
:::

The second version of the fragment of list locals extends the first with the elements of a list local, and is the fragment of list locals. An element `xs[i]` of a list variable, at any index of the fragment, stands wherever a scalar expression goes. A scalar expression may be a statement on its own. An element may be assigned. An `append` statement adds an element. A `pop` takes one out and occurs only as a statement or as the whole initializer or assigned value of a scalar variable. A whole list may be assigned a literal, and a list variable may be declared without a value. An element is never passed to a `mut` parameter.

:::readable MojoGrimoire.Soundness.ListFunctions.v2.noElemMut
*Definition: no element passed `mut`.* No argument of a call of a function of the program is an element of a list that the function takes `mut`.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.expr MojoGrimoire.Soundness.ListFunctions.v2.exprs MojoGrimoire.Soundness.ListFunctions.v2.exprs_eq_all
*Definition: the expressions of the fragment.* In a function whose list variables are a given list of names, an expression of the fragment is an integer or Boolean literal; a variable that is no list variable; an element of a list variable at an index of the fragment; a call that runs no code of a struct, either of the standard library's `len` of one variable, in a program that declares no function named `len`, or with arguments of the fragment, none of them an element that the callee takes `mut`; or an operator on expressions of the fragment. A list of expressions is of the fragment when each one is.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.literal MojoGrimoire.Soundness.ListFunctions.v2.pop MojoGrimoire.Soundness.ListFunctions.v2.change MojoGrimoire.Soundness.ListFunctions.v2.listDecl
*Definition: literals, `pop`, changes and list declarations.* A literal of the fragment has the type `List[u]`, with `u` an `Int` or a `Bool`, and elements of the fragment. A `pop` of the fragment is a call of `pop` on a list variable, with no index or an index of the fragment. A change is a call of `append` on a list variable with an element of the fragment, or such a `pop`. A list variable of the type `List[u]`, with `u` an `Int` or a `Bool`, is declared with no value, or with a literal of that same type whose elements are expressions of the fragment.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.stmt MojoGrimoire.Soundness.ListFunctions.v2.block
*Definition: the statements of the fragment.* A statement of the fragment is `pass`; an expression of the fragment on its own, or a change; `return`, with no value or an expression of the fragment; the declaration of a list variable, as above, or of a scalar that is no list variable, with no value, an expression of the fragment or a `pop`; the assignment of a list variable from an expression or a literal of the fragment, or of any other variable from an expression of the fragment or a `pop`; the assignment of an element of a list variable, at an index of the fragment, from an expression of the fragment; `print` of expressions of the fragment; or `if` and `while` on a condition of the fragment, with blocks of the fragment. A block is a sequence of such statements.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.function MojoGrimoire.Soundness.ListFunctions.v2 MojoGrimoire.Soundness.ListFunctions
*Definition: the second version of the fragment.* A function of the fragment takes scalar parameters, none named like one of its list variables, returns `None`, an `Int` or a `Bool`, returns no reference, and has a body of the fragment's statements over its list variables. A program of the fragment declares structs, if any, that have no destructor and that making destruction explicit leaves as they are, and every one of its functions is of the fragment and runs no code of a struct in its calls. The fragment of list locals is this second version.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.noElemMut_scalar MojoGrimoire.Soundness.ListFunctions.v2.expr_of_avoids MojoGrimoire.Soundness.ListFunctions.v2.exprs_of_avoids
No argument of a call of scalar expressions is an element. A scalar expression that avoids the list variables, none of whose calls runs code of a struct, is an expression of the fragment, and so are such arguments.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.stmt_of_list MojoGrimoire.Soundness.ListFunctions.v2.block_of_list MojoGrimoire.Soundness.ListFunctions.v1.included
A statement or a block of the first version of the fragment, none of whose calls runs code of a struct, is one of the second version. So every program that the first version covers, the fragment of list locals covers.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.contains
Every program that the fragment of list locals covers, the second version covers, since the fragment is the second version.
:::

```pins
MojoGrimoire.Soundness.ListFunctions.v2.noElemMut 5307775826392268826

MojoGrimoire.Soundness.ListFunctions.v2.expr 18124421286215342300

MojoGrimoire.Soundness.ListFunctions.v2.exprs 7960135235805509591

MojoGrimoire.Soundness.ListFunctions.v2.exprs_eq_all 3560166753925385698

MojoGrimoire.Soundness.ListFunctions.v2.literal 13498198460569634258

MojoGrimoire.Soundness.ListFunctions.v2.pop 12021699207104102864

MojoGrimoire.Soundness.ListFunctions.v2.change 13215294042936198392

MojoGrimoire.Soundness.ListFunctions.v2.listDecl 18029607929459922386

MojoGrimoire.Soundness.ListFunctions.v2.stmt 13750429411408549252

MojoGrimoire.Soundness.ListFunctions.v2.block 12682690221676236636

MojoGrimoire.Soundness.ListFunctions.v2.function 14492270397369219032

MojoGrimoire.Soundness.ListFunctions.v2 16052301113787643025

MojoGrimoire.Soundness.ListFunctions 15506158041348248739

MojoGrimoire.Soundness.ListFunctions.v2.noElemMut_scalar 6069422676861457068

MojoGrimoire.Soundness.ListFunctions.v2.expr_of_avoids 16727349367848551428

MojoGrimoire.Soundness.ListFunctions.v2.exprs_of_avoids 3250878831635897936

MojoGrimoire.Soundness.ListFunctions.v2.stmt_of_list 11863266216638040537

MojoGrimoire.Soundness.ListFunctions.v2.block_of_list 18422022520838118914

MojoGrimoire.Soundness.ListFunctions.v1.included 13323257458215929817

MojoGrimoire.Soundness.ListFunctions.v2.contains 10216819434353095321
```
