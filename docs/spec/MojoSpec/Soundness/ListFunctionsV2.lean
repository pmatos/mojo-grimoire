import VersoManual
import MojoGrimoire.Soundness.ListFunctionsV2
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness of reading and changing list elements" =>

:::moduleDocs
:::

Every program of the second version of the fragment of list locals, which reads and changes the elements of its list locals, belongs to the shared grammar of the soundness proof. Each of its expressions, statements and blocks is one of that grammar, in a function with no struct parameters and no references, so the soundness of the shared grammar carries over to the fragment.

:::readable MojoGrimoire.Soundness.ListFunctions.v2.noElemMut_shared
The fragment and the shared grammar require the same arguments of a call not to be an element passed to a `mut` parameter: they pair each parameter with its argument in opposite orders, which does not change the requirement.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.expr_shared MojoGrimoire.Soundness.ListFunctions.v2.exprs_shared MojoGrimoire.Soundness.ListFunctions.v2.operand_shared MojoGrimoire.Soundness.ListFunctions.v2.exprs_shared_all
An expression of the fragment is an operand of the shared grammar in a function with no struct parameters and no references, and it names the list variables only as the shared grammar allows: as a list whose element it reads, or as the argument of the standard library's `len`. The same holds of each expression of a list of them, such as the arguments of a call or the elements of a literal.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.pop_shared MojoGrimoire.Soundness.ListFunctions.v2.change_shared MojoGrimoire.Soundness.ListFunctions.v2.literal_shared MojoGrimoire.Soundness.ListFunctions.v2.listDecl_shared
A `pop` of the fragment, with or without an index, is one of the shared grammar, and so is a change, an `append` or a `pop` as a statement. A list literal of the fragment assigned to a whole list variable, and the declaration of a list variable with a literal or with no value, are also those of the shared grammar.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.stmt_shared MojoGrimoire.Soundness.ListFunctions.v2.block_shared
Each statement of the fragment is one of the shared grammar, in a function with no struct parameters and no references, and so is each block made of such statements.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.v2.ops
Every program of the second version of the fragment of list locals belongs to the shared grammar `OpFunctions`: its structs declare no destructor and making destruction explicit leaves them as they are, and each function takes scalar parameters named like none of its list variables or references, returns `None`, an `Int` or a `Bool`, has no origin and has a body of the shared grammar: it takes only scalar parameters, so it has no struct parameters, and its body is a block of the fragment, which binds no reference, so it has no references.
:::

:::readable MojoGrimoire.Soundness.soundListFunctionsV2
Every valid source program of the second version of the fragment of list locals, with its implicit operations made explicit once, finishes, runs out of fuel or stack, or stops at an index out of bounds, at every fuel and the default stack depth. No run of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundListFunctions
The fragment of list locals is its second version, so every one of its programs has the same guarantee.
:::

```pins
MojoGrimoire.Soundness.ListFunctions.v2.noElemMut_shared 14812670124080175413

MojoGrimoire.Soundness.ListFunctions.v2.expr_shared 16310848299556726463

MojoGrimoire.Soundness.ListFunctions.v2.exprs_shared 5348057210365873426

MojoGrimoire.Soundness.ListFunctions.v2.operand_shared 10577130373018254670

MojoGrimoire.Soundness.ListFunctions.v2.exprs_shared_all 17212697508164840114

MojoGrimoire.Soundness.ListFunctions.v2.pop_shared 7008981934740370404

MojoGrimoire.Soundness.ListFunctions.v2.change_shared 14540768096218874048

MojoGrimoire.Soundness.ListFunctions.v2.literal_shared 11749019551015903605

MojoGrimoire.Soundness.ListFunctions.v2.listDecl_shared 9771895678848914737

MojoGrimoire.Soundness.ListFunctions.v2.stmt_shared 1941461866964971989

MojoGrimoire.Soundness.ListFunctions.v2.block_shared 17489223321588606571

MojoGrimoire.Soundness.ListFunctions.v2.ops 1322997734981043794

MojoGrimoire.Soundness.soundListFunctionsV2 14023232921188832075

MojoGrimoire.Soundness.soundListFunctions 16086946737826504694
```
