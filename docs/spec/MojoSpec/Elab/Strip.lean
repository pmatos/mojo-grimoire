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
(`isTempName`). `stripProgram_elabProgram`, in the next section, says exactly that a program and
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
`dropIfPresent` in it removed, and every declaration of a hidden variable
(`isTempName`) and every discard of one, inside branches and loop bodies too, and the drops and temporaries erased from
its expressions. The copies of a cleanup that agree once erased become one
(`eraseCopy`).
:::

:::readable MojoGrimoire.Elab.stripFun MojoGrimoire.Elab.stripStruct MojoGrimoire.Elab.stripProgram
*Definition: erasing the drops of a program.* Every body of the program,
with its drops erased. The initializers that a struct declares before its last are among its methods, under names of their own (`renameInits`).
:::

:::readable MojoGrimoire.Elab.stripBlock_wayCopies
Copies of a cleanup that all erase to one block erase to that block, once.
:::

:::readable MojoGrimoire.Elab.stripBlock_skipEntry
Skipping the entry drop of an `out` result erases no statement.
:::

:::readable MojoGrimoire.Elab.stripBlock_append MojoGrimoire.Elab.stripBlock_drops MojoGrimoire.Elab.stripBlock_dropList MojoGrimoire.Elab.stripBlock_dropGroups MojoGrimoire.Elab.stripBlock_dropsAfter
*Lemma.* Erasing drops distributes over concatenation, erases the drops
that the destruction of values adds to nothing, those of a statement's
values, the kept ones last, included, and erases a list of drops to
nothing.
:::

:::readable MojoGrimoire.Elab.stripExpr_withDropsOf MojoGrimoire.Elab.stripExpr_elabExpr MojoGrimoire.Elab.stripExprs_elabOps MojoGrimoire.Elab.stripExpr_elabLate MojoGrimoire.Elab.stripExpr_elabWrapped MojoGrimoire.Elab.stripPlace_elabPlace
*Lemma: expressions.* Erasing the drops of an operation that the destruction of values
wraps gives the operation, and erasing the drops of an explicit
expression, or list of operands, gives what was made explicit, with its drops
erased. This includes releases passed to a getter after an earlier copy,
and the drops of an element of an `Int` read late.
The proof is by mutual induction on expressions and lists of them.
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

:::readable MojoGrimoire.Elab.stripExpr_beforeStore MojoGrimoire.Elab.stripExpr_dropsLast MojoGrimoire.Elab.stripExpr_clearEarly MojoGrimoire.Elab.stripExpr_ite_clearEarly MojoGrimoire.Elab.stripPlace_writeBack MojoGrimoire.Elab.stripPlace_writeTarget MojoGrimoire.Elab.stripBlock_elabAssign
*Lemma: assignments.* Destroying values before an assignment stores its
value only wraps the value in drops, and moving the drops of its top
operation to the store only removes drops. What dies before an element is
found again only adds drops to an index of the target. So erasing the drops of an explicit assignment gives the
assignment, with its drops erased.
:::

:::readable MojoGrimoire.Elab.takeWhile_holds MojoGrimoire.Elab.stripBlock_of_drops MojoGrimoire.Elab.stripStmt_spareFor MojoGrimoire.Elab.stripBlock_map_spareFor
*Lemma: sparing a `finally`'s values.* A block of drops erases to
nothing, so taking some drops off the start of a handler erases to the
same statements.
:::

:::readable MojoGrimoire.Elab.stripExpr_elabReturn MojoGrimoire.Elab.stripBlock_elabStmt MojoGrimoire.Elab.stripBlock_elabBlockLive MojoGrimoire.Elab.stripBlock_elabBlock MojoGrimoire.Elab.stripBlock_elabBody
*Lemma: statements, blocks and bodies.* Erasing the drops of the
explicit value of a `return` gives the value, and erasing the drops of
an explicit statement, block or body gives what was made explicit, with its
drops erased. The proof is by mutual induction on statements and blocks,
using the lemmas on expressions.
:::

:::readable MojoGrimoire.Elab.stripExpr_indexExpr
*Lemma.* Erasing the drops of an index's early releases, and of the wrapper after it, leaves the erasure of the index itself.
:::

```pins
MojoGrimoire.Elab.stripBlock_map_spareFor 14590863163629503455

MojoGrimoire.Elab.stripStmt_spareFor 14458963171425555162

MojoGrimoire.Elab.stripBlock_of_drops 3320362373919505892

MojoGrimoire.Elab.takeWhile_holds 3548177285871272350

MojoGrimoire.Elab.stripPlace 6552404384500111560

MojoGrimoire.Elab.stripExpr 9414606451189143821

MojoGrimoire.Elab.stripExprs 15439843102789124901

MojoGrimoire.Elab.stripStmt 14650681906797481267

MojoGrimoire.Elab.stripBlock 14094523031349604129

MojoGrimoire.Elab.stripFun 15127526454931798303

MojoGrimoire.Elab.stripStruct 1852859502674451487

MojoGrimoire.Elab.stripProgram 9933640476205358432

MojoGrimoire.Elab.stripBlock_skipEntry 15517074564439788736

MojoGrimoire.Elab.stripBlock_append 10596474743498736055

MojoGrimoire.Elab.stripBlock_drops 10018745421357345256

MojoGrimoire.Elab.stripBlock_dropsAfter 3157284798814314818

MojoGrimoire.Elab.stripExpr_withDropsOf 11387281384387750448

MojoGrimoire.Elab.stripExpr_elabExpr 6965392299872367313

MojoGrimoire.Elab.stripExprs_elabOps 9409893299747842112

MojoGrimoire.Elab.stripExpr_elabLate 6284877840310409700

MojoGrimoire.Elab.stripPlace_elabPlace 1413732144484609802

MojoGrimoire.Elab.stripExprs_elabPrintOps 4068548137934973793

MojoGrimoire.Elab.stripExpr_buildInPlace 16763854816945643075

MojoGrimoire.Elab.stripExpr_beforeStore 11040903948677819107

MojoGrimoire.Elab.stripPlace_writeBack 13569137484238375817

MojoGrimoire.Elab.stripPlace_writeTarget 5633959283948146793

MojoGrimoire.Elab.stripBlock_elabAssign 14515163848837555453

MojoGrimoire.Elab.stripExpr_elabReturn 7311537202288499720

MojoGrimoire.Elab.stripBlock_elabStmt 2996996692697087076

MojoGrimoire.Elab.stripBlock_elabBlockLive 3714860641207120019

MojoGrimoire.Elab.stripBlock_elabBlock 8312076924829132617

MojoGrimoire.Elab.stripBlock_elabBody 3548528805236752571

MojoGrimoire.Elab.stripExpr_indexExpr 16754816912487468604

MojoGrimoire.Elab.stripBlock_dropList 14643996863697002483

MojoGrimoire.Elab.stripBlock_dropGroups 13023193329286608957

MojoGrimoire.Elab.stripExpr_elabWrapped 14319790565645667567

MojoGrimoire.Elab.stripExpr_clearEarly 9085040476002626549

MojoGrimoire.Elab.stripExpr_ite_clearEarly 9621261796138962849

MojoGrimoire.Elab.stripBlock_wayCopies 11264974393443538444

MojoGrimoire.Elab.stripExpr_dropsLast 90115523713909967
```
