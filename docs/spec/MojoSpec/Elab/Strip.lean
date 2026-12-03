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

:::moduleDocs (fingerprint := "16939842644571304392")
:::

Elaboration only inserts drops and the hidden variables of temporaries.
`stripProgram` erases every `drop` statement, every `withDrops`, every
`temp`, and every declaration of a variable whose name starts with `%`
(`isTempName`). `stripProgram_elabProgram` says exactly that a program and
its elaboration erase to the same program. It says nothing about where the
inserted parts are, nor about a program that already holds some of them,
which loses them on both sides. A parsed program holds none: the parser
makes no `drop`, `withDrops` or `temp`, and no name starts with `%`, an
operator in Mojo. For such a program, elaboration changes only what the
erasure erases, and so when values are destroyed.

:::readable MojoGrimoire.Elab.stripPlace MojoGrimoire.Elab.stripExpr MojoGrimoire.Elab.stripExprs (fingerprint := "13233074302161420519")
*Definition: erasing drops from expressions.* A place or an expression with
every $`\mathsf{drops}(e; p^*; q^*; r^*)` and every $`\mathsf{temp}~x := e` in
it replaced by $`e`, at every depth.
:::

:::readable MojoGrimoire.Elab.stripStmt MojoGrimoire.Elab.stripBlock (fingerprint := "6532171878101081865")
*Definition: erasing drops.* A statement or block with every `drop` and
`dropIfPresent` in it removed, and every declaration of a hidden variable (`isTempName`), inside
branches and loop bodies too, and the drops and temporaries erased from
its expressions.
:::

:::readable MojoGrimoire.Elab.stripFun MojoGrimoire.Elab.stripStruct MojoGrimoire.Elab.stripProgram (fingerprint := "4132834312086351755")
*Definition: erasing the drops of a program.* Every body of the program,
with its drops erased. The initializers a struct declares before its last (`replacedInits`) are left as parsed: nothing runs them.
:::

:::readable MojoGrimoire.Elab.stripBlock_append MojoGrimoire.Elab.stripBlock_drops (fingerprint := "18319415859729765720")
*Lemma.* Erasing drops distributes over concatenation, and erases the drops
that elaboration adds to nothing.
:::

:::readable MojoGrimoire.Elab.stripExpr_withDropsOf MojoGrimoire.Elab.stripExpr_elabExpr MojoGrimoire.Elab.stripExprs_elabOps MojoGrimoire.Elab.stripExpr_elabLate MojoGrimoire.Elab.stripPlace_elabPlace (fingerprint := "12121844542401999068")
*Lemma: expressions.* Erasing the drops of an operation that elaboration
wraps gives the operation, and erasing the drops of an elaborated
expression, or list of operands, gives what was elaborated, with its drops
erased. The proof is by mutual induction on expressions and lists of them.
:::

:::readable MojoGrimoire.Elab.stripExprs_elabPrintOps (fingerprint := "4068548137934973793")
*Lemma: the operands of print.* Erasing the drops of the elaborated
operands of `print` gives the operands, with their drops erased, by
induction on the list of operands.
:::

:::readable MojoGrimoire.Elab.stripExpr_throughRef (fingerprint := "3007530083037032864")
*Lemma: values built in place.* Destroying the old value of a reference
in place only adds a drop to the operation that builds the new value, so
erasing the drops gives the elaborated value with its drops erased.
:::

:::readable MojoGrimoire.Elab.stripExpr_beforeStore MojoGrimoire.Elab.stripBlock_elabAssign (fingerprint := "17696069346434783585")
*Lemma: assignments.* Destroying values before an assignment stores its
value only wraps the value in drops, so erasing the drops of an elaborated assignment gives the
assignment, with its drops erased (#252).
:::

:::readable MojoGrimoire.Elab.stripExpr_elabReturn MojoGrimoire.Elab.stripBlock_elabStmt MojoGrimoire.Elab.stripBlock_elabBlockLive MojoGrimoire.Elab.stripBlock_elabBlock MojoGrimoire.Elab.stripBlock_elabBody (fingerprint := "8552418987395670685")
*Lemma: statements, blocks and bodies.* Erasing the drops of the
elaborated value of a `return` gives the value, and erasing the drops of
an elaborated statement, block or body gives what was elaborated, with its
drops erased. The proof is by mutual induction on statements and blocks,
using the lemmas on expressions.
:::

:::readable MojoGrimoire.Elab.isTempName_tempName MojoGrimoire.Elab.stripBlock_tempDecls MojoGrimoire.Elab.stripExpr_wrapTemp MojoGrimoire.Elab.stripPlace_tempPlace MojoGrimoire.Elab.stripExpr_tempExpr MojoGrimoire.Elab.stripExprs_tempArgs MojoGrimoire.Elab.stripBlock_withTemps MojoGrimoire.Elab.stripBlock_tempStmt MojoGrimoire.Elab.stripBlock_tempBlock (fingerprint := "9151839084587273634")
*Lemma: temporaries.* The declarations of hidden variables erase to
nothing, and so does a temporary in an argument. So naming the
temporaries of an expression, a list of arguments, a statement or a block,
and declaring their hidden variables, gives what it named once erased. The
proof is by mutual induction on expressions and lists of them, then on
statements and blocks.
:::

:::readable MojoGrimoire.Elab.stripProgram_elabProgram (fingerprint := "18027251158332834446")
*Theorem: elaboration only inserts drops.* A program and its elaboration
are the same once their drops, `withDrops`, temporaries and declarations
of `%`-named variables are erased. That is all it says. A parsed program
holds none of these, since no Mojo name starts with `%`, so for a parsed
program elaboration changes only when values are destroyed.
:::
