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
erases it too. So do naming temporaries and marking the elements of an
`Int` read late, which only insert hidden variables and wrappers, and a
program and its explicit form still erase to the same program.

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

:::readable MojoGrimoire.Elab.isTempName_tempName MojoGrimoire.Elab.stripBlock_tempDecls MojoGrimoire.Elab.stripExpr_wrapTemp MojoGrimoire.Elab.tempArgs_length MojoGrimoire.Elab.stripExprs_wrapLateGetters MojoGrimoire.Elab.stripPlace_tempPlace MojoGrimoire.Elab.stripExpr_tempExpr MojoGrimoire.Elab.stripExprs_tempArgs MojoGrimoire.Elab.stripBlock_withTemps MojoGrimoire.Elab.stripBlock_tempStmt MojoGrimoire.Elab.stripBlock_tempBlock MojoGrimoire.Elab.stripBlock_useTemps MojoGrimoire.Elab.stripStmt_keepStmt MojoGrimoire.Elab.stripBlock_keepBlock MojoGrimoire.Elab.stripBlock_namedTemps
*Lemma: temporaries.* The declarations of hidden variables erase to
nothing, and so does a temporary in an argument. Naming the subscripts
read late inserts hidden variables too, and keeps the number of arguments.
So naming the temporaries of an expression, a list of arguments, a
statement or a block, and declaring their hidden variables, gives what it
named once erased. The uses that a call that never returns makes of them erase
to nothing too (`stripBlock_keepBlock`). The proof is by mutual induction on expressions and
lists of them, then on statements and blocks.
:::

:::readable MojoGrimoire.Elab.stripExpr_markExpr MojoGrimoire.Elab.stripPlace_markPlace MojoGrimoire.Elab.stripExprs_markArgs MojoGrimoire.Elab.stripStmt_markStmt MojoGrimoire.Elab.stripBlock_markBlock
*Lemma: marks.* Marking the elements of an `Int` read late only wraps them
in empty drops, so a marked expression, list of them, statement or block
erases to what it erases to unmarked. The proof is by mutual induction on
places, expressions and lists of them, then on statements and blocks.
:::

:::readable MojoGrimoire.Elab.stripBlock_oldWholeDrop MojoGrimoire.Elab.stripBlock_wholeDrops
*Lemma: a `deinit` parameter assigned whole.* Inserting the drop of the
old value of a `deinit` parameter assigned whole only adds a `drop`, so
the body erases to what it erases to without it.
:::

:::readable MojoGrimoire.Elab.stripProgram_elabProgram
*Theorem: the destruction of values only inserts drops.* A program and its explicit form
are the same once their drops, `withDrops`, temporaries and declarations
of `%`-named variables are erased. That is all it says. A program as written
holds none of these, since no Mojo name starts with `%`, so for such a
program making destruction explicit changes only when values are destroyed.
:::

```pins
MojoGrimoire.Elab.isTempName_tempName 10372559982166825611

MojoGrimoire.Elab.stripBlock_tempDecls 5720207057485883746

MojoGrimoire.Elab.stripExpr_wrapTemp 18406781487900662193

MojoGrimoire.Elab.tempArgs_length 13523490773541114476

MojoGrimoire.Elab.stripExprs_wrapLateGetters 12266609235485498050

MojoGrimoire.Elab.stripPlace_tempPlace 985400755016153338

MojoGrimoire.Elab.stripExpr_tempExpr 1740343528261086505

MojoGrimoire.Elab.stripExprs_tempArgs 6673060015752484082

MojoGrimoire.Elab.stripBlock_withTemps 15683232266112213247

MojoGrimoire.Elab.stripBlock_tempStmt 4247727014906754289

MojoGrimoire.Elab.stripBlock_tempBlock 11391351878406595624

MojoGrimoire.Elab.stripStmt_drop 5189997553897179271

MojoGrimoire.Elab.stripBlock_insertRead 9754658408875114245

MojoGrimoire.Elab.stripPlace_readPlace 5467608111060819928

MojoGrimoire.Elab.stripExpr_readExpr 4643424329843998797

MojoGrimoire.Elab.stripExprs_readExprs 10510459214828420069

MojoGrimoire.Elab.stripExpr_comp_readExpr 6889954105800240162

MojoGrimoire.Elab.stripStmt_readStmt 18422602127280314297

MojoGrimoire.Elab.stripBlock_readBlock 12005631933568370899

MojoGrimoire.Elab.stripBlock_ordered 4235430591030261988

MojoGrimoire.Elab.stripProgram_elabProgram 18027251158332834446

MojoGrimoire.Elab.stripExpr_markExpr 47743558443321868

MojoGrimoire.Elab.stripPlace_markPlace 7025809626270397104

MojoGrimoire.Elab.stripExprs_markArgs 10124414822234336197

MojoGrimoire.Elab.stripStmt_markStmt 1887380264132385757

MojoGrimoire.Elab.stripBlock_markBlock 5522777694272679425

MojoGrimoire.Elab.stripBlock_oldWholeDrop 11726046099311575672

MojoGrimoire.Elab.stripBlock_wholeDrops 14559007703351877061

MojoGrimoire.Elab.stripBlock_useTemps 13746538971941659971

MojoGrimoire.Elab.stripStmt_keepStmt 2623091929427108747

MojoGrimoire.Elab.stripBlock_keepBlock 8338989541498078827

MojoGrimoire.Elab.stripBlock_namedTemps 300209203916095360
```
