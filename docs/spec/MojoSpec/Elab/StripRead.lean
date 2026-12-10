import VersoManual
import MojoGrimoire.Elab.StripRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.StripRead`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Read order adds only drops: readable blocks" =>

:::moduleDocs
:::

Putting the fields of a parameter that dies field by field in the order
that each operation reads them only moves drops, so the erasure of drops
erases it too, and a program and its explicit form still erase to the
same program.

:::readable MojoGrimoire.Elab.stripStmt_drop MojoGrimoire.Elab.stripBlock_insertRead
*Lemma: moving a drop.* A drop erases to nothing, so a block with a drop
moved among its first drops erases to the block.
:::

:::readable MojoGrimoire.Elab.stripPlace_readPlace MojoGrimoire.Elab.stripExpr_readExpr MojoGrimoire.Elab.stripExprs_readExprs MojoGrimoire.Elab.stripExpr_comp_readExpr
*Lemma: read order in expressions.* A place, an expression or a list of
them with the drops of each operation in read order erases to itself.
The proof is by mutual induction on places, expressions and lists of them.
:::

:::readable MojoGrimoire.Elab.stripStmt_readStmt MojoGrimoire.Elab.stripBlock_readBlock MojoGrimoire.Elab.stripBlock_ordered
*Lemma: read order in blocks.* A statement or a block with its drops in
read order erases to itself, and so does a function's body, whether or not
a parameter of it dies field by field. The proof is by mutual induction on
statements and blocks.
:::

:::readable MojoGrimoire.Elab.stripProgram_elabProgram
*Theorem: the destruction of values only inserts drops.* A program and its explicit form
are the same once their drops, `withDrops`, temporaries and declarations
of `%`-named variables are erased. That is all it says. A program as written
holds none of these, since no Mojo name starts with `%`, so for such a
program making destruction explicit changes only when values are destroyed.
:::

```pins
MojoGrimoire.Elab.stripStmt_drop 5189997553897179271

MojoGrimoire.Elab.stripBlock_insertRead 11443322785921783238

MojoGrimoire.Elab.stripPlace_readPlace 13593546904160847120

MojoGrimoire.Elab.stripExpr_readExpr 6379520970603203952

MojoGrimoire.Elab.stripExprs_readExprs 7442619709706244048

MojoGrimoire.Elab.stripExpr_comp_readExpr 15763814767686258434

MojoGrimoire.Elab.stripStmt_readStmt 13501655922959758538

MojoGrimoire.Elab.stripBlock_readBlock 12715004841995453204

MojoGrimoire.Elab.stripBlock_ordered 11855105092250706884

MojoGrimoire.Elab.stripProgram_elabProgram 18027251158332834446
```
