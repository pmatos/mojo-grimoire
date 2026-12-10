import VersoManual
import MojoGrimoire.Elab.Strip
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Strip`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Elaboration only inserts drops: readable blocks" =>

:::moduleDocs
:::

The destruction of values only inserts drops and the hidden variables of temporaries.
`stripProgram` erases every `drop` statement, every `withDrops`, every
`temp`, and every declaration of a variable whose name starts with `%`
(`isTempName`). `stripProgram_elabProgram` says exactly that a program and
its explicit form erase to the same program. It says nothing about where the
inserted parts are, nor about a program that already holds some of them,
which loses them on both sides. A program as written holds none: its
syntax has no `drop`, `withDrops` or `temp`, and no name starts with `%`,
an operator in Mojo. For such a program, making destruction explicit
changes only what the erasure erases, and so when values are destroyed.

:::readable MojoGrimoire.Elab.stripPlace MojoGrimoire.Elab.stripExpr MojoGrimoire.Elab.stripExprs
*Definition: erasing drops from expressions.* A place or an expression with
every $`\mathsf{drops}(e; p^*; q^*; r^*)` and every $`\mathsf{temp}~x := e` in
it replaced by $`e`, at every depth.
:::

:::readable MojoGrimoire.Elab.stripStmt MojoGrimoire.Elab.stripBlock
*Definition: erasing drops.* A statement or block with every `drop` and
`dropIfPresent` in it removed, and every declaration of a hidden variable (`isTempName`), inside
branches and loop bodies too, and the drops and temporaries erased from
its expressions.
:::

:::readable MojoGrimoire.Elab.stripFun MojoGrimoire.Elab.stripStruct MojoGrimoire.Elab.stripProgram
*Definition: erasing the drops of a program.* Every body of the program,
with its drops erased. The initializers a struct declares before its last (`replacedInits`) are left as written: nothing runs them.
:::

:::readable MojoGrimoire.Elab.stripBlock_skipEntry
Skipping the entry drop of an `out` result erases no statement.
:::

:::readable MojoGrimoire.Elab.stripBlock_append MojoGrimoire.Elab.stripBlock_drops MojoGrimoire.Elab.stripBlock_dropList MojoGrimoire.Elab.stripBlock_dropsAfter
*Lemma.* Erasing drops distributes over concatenation, erases the drops
that the destruction of values adds to nothing, those of a statement's
values, the kept ones last, included, and erases a list of drops to
nothing.
:::

:::readable MojoGrimoire.Elab.stripExpr_withDropsOf MojoGrimoire.Elab.stripExpr_elabExpr MojoGrimoire.Elab.stripExprs_elabOps MojoGrimoire.Elab.stripExpr_elabLate MojoGrimoire.Elab.stripPlace_elabPlace
*Lemma: expressions.* Erasing the drops of an operation that the destruction of values
wraps gives the operation, and erasing the drops of an explicit
expression, or list of operands, gives what was made explicit, with its drops
erased. The proof is by mutual induction on expressions and lists of them.
:::

:::readable MojoGrimoire.Elab.stripExprs_elabPrintOps
*Lemma: the operands of print.* Erasing the drops of the explicit
operands of `print` gives the operands, with their drops erased, by
induction on the list of operands.
:::

:::readable MojoGrimoire.Elab.stripExpr_buildInPlace
*Lemma: values built in place.* Destroying the old value that an assignment
replaces in place only adds a drop to the operation that builds the new
value, so erasing the drops gives the explicit value with its drops
erased.
:::

:::readable MojoGrimoire.Elab.stripExpr_beforeStore MojoGrimoire.Elab.stripBlock_elabAssign
*Lemma: assignments.* Destroying values before an assignment stores its
value only wraps the value in drops, so erasing the drops of an explicit assignment gives the
assignment, with its drops erased.
:::

:::readable MojoGrimoire.Elab.stripExpr_elabReturn MojoGrimoire.Elab.stripBlock_elabStmt MojoGrimoire.Elab.stripBlock_elabBlockLive MojoGrimoire.Elab.stripBlock_elabBlock MojoGrimoire.Elab.stripBlock_elabBody
*Lemma: statements, blocks and bodies.* Erasing the drops of the
explicit value of a `return` gives the value, and erasing the drops of
an explicit statement, block or body gives what was made explicit, with its
drops erased. The proof is by mutual induction on statements and blocks,
using the lemmas on expressions.
:::

:::readable MojoGrimoire.Elab.isTempName_tempName MojoGrimoire.Elab.stripBlock_tempDecls MojoGrimoire.Elab.stripExpr_wrapTemp MojoGrimoire.Elab.tempArgs_length MojoGrimoire.Elab.stripExprs_wrapLateGetters MojoGrimoire.Elab.stripPlace_tempPlace MojoGrimoire.Elab.stripExpr_tempExpr MojoGrimoire.Elab.stripExprs_tempArgs MojoGrimoire.Elab.stripBlock_withTemps MojoGrimoire.Elab.stripBlock_tempStmt MojoGrimoire.Elab.stripBlock_tempBlock
*Lemma: temporaries.* The declarations of hidden variables erase to
nothing, and so does a temporary in an argument. Naming the subscripts
read late inserts hidden variables too, and keeps the number of arguments.
So naming the temporaries of an expression, a list of arguments, a
statement or a block, and declaring their hidden variables, gives what it
named once erased. The proof is by mutual induction on expressions and
lists of them, then on statements and blocks.
:::

:::readable MojoGrimoire.Elab.stripProgram_elabProgram
*Theorem: the destruction of values only inserts drops.* A program and its explicit form
are the same once their drops, `withDrops`, temporaries and declarations
of `%`-named variables are erased. That is all it says. A program as written
holds none of these, since no Mojo name starts with `%`, so for such a
program making destruction explicit changes only when values are destroyed.
:::

:::readable MojoGrimoire.Elab.stripExpr_indexExpr
*Lemma.* Erasing the drops of an index's early releases, and of the wrapper after it, leaves the erasure of the index itself.
:::

```pins
MojoGrimoire.Elab.stripPlace 13126059197380780170

MojoGrimoire.Elab.stripExpr 13793943935072921338

MojoGrimoire.Elab.stripExprs 2697620207272560440

MojoGrimoire.Elab.stripStmt 7725819214509944207

MojoGrimoire.Elab.stripBlock 4552548916396914129

MojoGrimoire.Elab.stripFun 1402633755800676764

MojoGrimoire.Elab.stripStruct 12921862695716982327

MojoGrimoire.Elab.stripProgram 13322195022071811682

MojoGrimoire.Elab.stripBlock_skipEntry 15517074564439788736

MojoGrimoire.Elab.stripBlock_append 10596474743498736055

MojoGrimoire.Elab.stripBlock_drops 10018745421357345256

MojoGrimoire.Elab.stripBlock_dropsAfter 13433474299241191825

MojoGrimoire.Elab.stripExpr_withDropsOf 11387281384387750448

MojoGrimoire.Elab.stripExpr_elabExpr 6965392299872367313

MojoGrimoire.Elab.stripExprs_elabOps 13655218329212624192

MojoGrimoire.Elab.stripExpr_elabLate 2886672565188414439

MojoGrimoire.Elab.stripPlace_elabPlace 1413732144484609802

MojoGrimoire.Elab.stripExprs_elabPrintOps 4068548137934973793

MojoGrimoire.Elab.stripExpr_buildInPlace 16763854816945643075

MojoGrimoire.Elab.stripExpr_beforeStore 6705167612561552979

MojoGrimoire.Elab.stripBlock_elabAssign 14515163848837555453

MojoGrimoire.Elab.stripExpr_elabReturn 7311537202288499720

MojoGrimoire.Elab.stripBlock_elabStmt 2996996692697087076

MojoGrimoire.Elab.stripBlock_elabBlockLive 3714860641207120019

MojoGrimoire.Elab.stripBlock_elabBlock 8312076924829132617

MojoGrimoire.Elab.stripBlock_elabBody 3548528805236752571

MojoGrimoire.Elab.isTempName_tempName 10372559982166825611

MojoGrimoire.Elab.stripBlock_tempDecls 5720207057485883746

MojoGrimoire.Elab.stripExpr_wrapTemp 18406781487900662193

MojoGrimoire.Elab.stripPlace_tempPlace 116369467364479160

MojoGrimoire.Elab.stripExpr_tempExpr 1463373572102748503

MojoGrimoire.Elab.stripExprs_tempArgs 9022204550176597595

MojoGrimoire.Elab.stripBlock_withTemps 15683232266112213247

MojoGrimoire.Elab.stripBlock_tempStmt 5471282385057613750

MojoGrimoire.Elab.stripBlock_tempBlock 5325295092015334147

MojoGrimoire.Elab.stripProgram_elabProgram 18027251158332834446

MojoGrimoire.Elab.stripExpr_indexExpr 16754816912487468604

MojoGrimoire.Elab.stripBlock_dropList 14643996863697002483

MojoGrimoire.Elab.tempArgs_length 10783419280807511771

MojoGrimoire.Elab.stripExprs_wrapLateGetters 12266609235485498050
```
