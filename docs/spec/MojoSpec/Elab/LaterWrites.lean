import VersoManual
import MojoGrimoire.Elab.LaterWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LaterWrites`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "What later statements assign: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.LaterWrites.Alike MojoGrimoire.Elab.LaterWrites.names MojoGrimoire.Elab.LaterWrites.bound_reach MojoGrimoire.Elab.LaterWrites.Alike.after MojoGrimoire.Elab.LaterWrites.names_parts MojoGrimoire.Elab.LaterWrites.names_fieldwise
*Definition: scopes alike.* What a block writes depends on its scope only through
the assigned parts, the variables that die field by field and the names
that denote references. Two scopes that agree on these are alike, whatever
their references may point into. A statement keeps the assigned parts and
binds the same names in both, so they stay alike after it.
:::

:::readable MojoGrimoire.Elab.LaterWrites.ask MojoGrimoire.Elab.LaterWrites.ask_value MojoGrimoire.Elab.LaterWrites.Query MojoGrimoire.Elab.LaterWrites.query MojoGrimoire.Elab.LaterWrites.query_value MojoGrimoire.Elab.LaterWrites.known
*Definition: asking for a slot.* A slot is assigned after a statement when the
rest of its block assigns it and its name denotes no reference there, or
when that block can reach its end and the slot is assigned past it. Past
the end of a branch or loop body comes what follows the branch or loop.
A suffix that falls through shares the question at the end of its block
if it adds no new writes to proper parts. This includes a store to a
whole variable with no assigned parts and a store to a field already
guaranteed to be replaced past the end. A return cuts off the inherited
writes.

A statement asks only for the proper parts that it defines. The work
counts the searches, one step each time a question passes to an enclosing
block, the lengths of the candidate and answer lists and a full scan of
the answers for each candidate.
:::

:::readable MojoGrimoire.Elab.LaterWrites.lookup MojoGrimoire.Elab.LaterWrites.indexed MojoGrimoire.Elab.LaterWrites.indexed_value
*Theorem about masked writes.* A hit in the index settles the question
even if a reference hides the write. Either a return cuts off the
inherited writes or the field was absent from them, since an inherited
field would have been omitted. For example, if `x` denotes a reference,
an indexed write to `x.a` gives a negative answer without asking any
enclosing loop. The same entry remains available before the binding
of `x`. Only a miss on a path that falls through needs the inherited
answer. This gives the same answer as the full list of writes.
:::

:::readable MojoGrimoire.Elab.LaterWrites.Tree MojoGrimoire.Elab.LaterWrites.Tree.known MojoGrimoire.Elab.LaterWrites.Tree.yes MojoGrimoire.Elab.LaterWrites.Tree.no MojoGrimoire.Elab.LaterWrites.OfStmt MojoGrimoire.Elab.LaterWrites.OfStmt.own MojoGrimoire.Elab.LaterWrites.OfBlock MojoGrimoire.Elab.LaterWrites.OfBlock.sum
*Definition: the answers for a body.* From the end of a block, each statement
gets the answers to its questions, those for the blocks that it holds
among them, and adds its own writes for the statements before it. For
`x.a = f()` followed by `if b: x.a = g()`, the first statement learns that
`x.a` is not assigned on every path. With an `else` that assigns `x.a` too,
it is.
:::

:::readable MojoGrimoire.Elab.LaterWrites.branch MojoGrimoire.Elab.LaterWrites.answers MojoGrimoire.Elab.LaterWrites.answers_eq MojoGrimoire.Elab.LaterWrites.cons MojoGrimoire.Elab.LaterWrites.cons_trees MojoGrimoire.Elab.LaterWrites.cons_sum MojoGrimoire.Elab.LaterWrites.visit MojoGrimoire.Elab.LaterWrites.walk MojoGrimoire.Elab.LaterWrites.stmt MojoGrimoire.Elab.LaterWrites.block
*Definition: when to count a summary.* A branch or loop defines no
proper parts of its own. Its children still need answers, but the
writes of the branch or loop can wait until an earlier statement or
an enclosing branch needs them. Count the visit once and charge any
extra search then. In particular, when a `while True` starts with
another such loop followed by `break`, the inner body needs no separate
search for the writes of that first statement. An ordinary branch
keeps the writes common to both arms. A case or a `while True` uses
the paths out, including those through its inner blocks.

A single statement can search for its parts directly. For a body,
count the preparation of the assigned paths once. All suffixes,
both arms of a branch and every search for paths out then use the
same selection. A binding can mask a write without altering these
paths.
:::

:::readable MojoGrimoire.Elab.LaterWrites.filter_mem MojoGrimoire.Elab.LaterWrites.stmt_own MojoGrimoire.Elab.LaterWrites.block_sum MojoGrimoire.Elab.LaterWrites.ask_block MojoGrimoire.Elab.LaterWrites.candidates_alike MojoGrimoire.Elab.LaterWrites.retained_known
*Theorem: the answers suffice.* At a branch a slot belongs to the
intersection exactly when both arms write it. The summary of each
statement and block gives the same members as the open summary.
A question about a proper part has the answer that all the writes give
(`mustWriteBlock`), in any scope alike. So the answers alone keep the
same parts in their variable as all the writes after the statement.
:::

```pins
MojoGrimoire.Elab.LaterWrites.Alike 3853500013510026547

MojoGrimoire.Elab.LaterWrites.names 12561787895970458211

MojoGrimoire.Elab.LaterWrites.bound_reach 6020221086255159483

MojoGrimoire.Elab.LaterWrites.Alike.after 15599017099427743023

MojoGrimoire.Elab.LaterWrites.names_parts 14306176835121019268

MojoGrimoire.Elab.LaterWrites.names_fieldwise 7665550962358701082

MojoGrimoire.Elab.LaterWrites.ask 11490080964838237783

MojoGrimoire.Elab.LaterWrites.ask_value 3846065977531939074

MojoGrimoire.Elab.LaterWrites.known 3117114425047859721

MojoGrimoire.Elab.LaterWrites.Tree 4630007343027941551

MojoGrimoire.Elab.LaterWrites.Tree.known 11854178113204949395

MojoGrimoire.Elab.LaterWrites.Tree.yes 4395010019558412201

MojoGrimoire.Elab.LaterWrites.Tree.no 17147549871559904564

MojoGrimoire.Elab.LaterWrites.OfStmt 16998601397327569955

MojoGrimoire.Elab.LaterWrites.OfBlock 11303239139175990517

MojoGrimoire.Elab.LaterWrites.branch 16602394293157425432

MojoGrimoire.Elab.LaterWrites.stmt 11191956458861671323

MojoGrimoire.Elab.LaterWrites.block 3216143612067869292

MojoGrimoire.Elab.LaterWrites.stmt_own 10639139272827441530

MojoGrimoire.Elab.LaterWrites.block_sum 14982005369398766420

MojoGrimoire.Elab.LaterWrites.ask_block 15829397746303942378

MojoGrimoire.Elab.LaterWrites.candidates_alike 8908956792123828337

MojoGrimoire.Elab.LaterWrites.retained_known 5995823620464262757

MojoGrimoire.Elab.LaterWrites.Query 15884683472259506499

MojoGrimoire.Elab.LaterWrites.query 5678128538685657950

MojoGrimoire.Elab.LaterWrites.query_value 4545509457317804306

MojoGrimoire.Elab.LaterWrites.OfStmt.own 5445042761159822373

MojoGrimoire.Elab.LaterWrites.OfBlock.sum 7559252550750073583

MojoGrimoire.Elab.LaterWrites.answers 7132930556633638281

MojoGrimoire.Elab.LaterWrites.answers_eq 1505054627072271481

MojoGrimoire.Elab.LaterWrites.cons 138285959922073262

MojoGrimoire.Elab.LaterWrites.cons_trees 16132500035122317821

MojoGrimoire.Elab.LaterWrites.cons_sum 16932584898846627758

MojoGrimoire.Elab.LaterWrites.filter_mem 10818497033593484487

MojoGrimoire.Elab.LaterWrites.lookup 6156565642060788960

MojoGrimoire.Elab.LaterWrites.indexed 620998936916200224

MojoGrimoire.Elab.LaterWrites.indexed_value 6540658855888428944

MojoGrimoire.Elab.LaterWrites.visit 60292499973526683

MojoGrimoire.Elab.LaterWrites.walk 1037325075179644572
```
