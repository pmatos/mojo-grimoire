import VersoManual
import MojoGrimoire.Elab.MustMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.MustMembers`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Writes across reference bindings" =>

:::moduleDocs
:::

An assignment to `x.a` replaces a part of `x` when `x` owns that part.
When `x` is a reference, the assignment writes through it. A summary of
a block can leave this distinction open until it is read in a given scope.

:::readable MojoGrimoire.Elab.Counted MojoGrimoire.Elab.Counted.any MojoGrimoire.Elab.Counted.any_value MojoGrimoire.Elab.Counted.contains MojoGrimoire.Elab.Counted.contains_value MojoGrimoire.Elab.Counted.bound MojoGrimoire.Elab.Counted.bound_value
*Definition.* A count accompanies each result. A search inspects each
entry through the first match, or every entry if none matches. This
applies both to membership in a list of places and to the binding of a
name. Each inspected entry counts once, along with any searches the
test itself makes.
:::

:::readable MojoGrimoire.Elab.Counted.filter MojoGrimoire.Elab.Counted.filter_value MojoGrimoire.Elab.Counted.prepend MojoGrimoire.Elab.Counted.prepend_value
*Definition.* Selecting the entries that pass a test inspects every
entry and counts the work of the test at each. Prepending one list to
another inspects just the entries of the first list. These counts leave
the resulting lists unchanged.
:::

:::readable MojoGrimoire.Elab.OpenMust MojoGrimoire.Elab.OpenMust.slot MojoGrimoire.Elab.OpenMust.slot_value MojoGrimoire.Elab.OpenMust.assignment MojoGrimoire.Elab.OpenMust.assignment_mem
*Definition.* A summary records the slots assigned on every path as if
no root named a reference. It also records whether to include writes
inherited from after the block. Each assignment to a slot writes that
slot and its assigned parts. All of them have the same root. If that
root names a reference, none of those writes is a write to its own slot.
:::

:::readable MojoGrimoire.Elab.OpenMust.step MojoGrimoire.Elab.OpenMust.stmt MojoGrimoire.Elab.OpenMust.block
*Definition.* Each statement counts once. A step from the end of a block
prepends the writes of one statement to those of the remaining suffix.
The writes of an `if` are common to its two branches. A loop might never
run, so it contributes no writes, but a `while True` contributes those of every path out of it, and a `match` those of every case. A `return` discards both the remaining
writes in its block and those inherited from after the block. A return
in one branch cuts off the suffix of that branch alone.
:::

:::readable MojoGrimoire.Elab.OpenMust.query MojoGrimoire.Elab.OpenMust.query_value MojoGrimoire.Elab.OpenMust.stmt_mem MojoGrimoire.Elab.OpenMust.block_mem MojoGrimoire.Elab.OpenMust.query_mem
*Theorem.* A slot belongs to the writes of a suffix in a given scope
if the summary lists it and its root names no reference there, or if
the suffix includes inherited writes and the slot belongs to them. The
binding of a reference in this scope leaves inherited writes intact.
This test gives exactly membership in `mustWriteBlock`.
:::

:::readable MojoGrimoire.Elab.OpenMust.stmt_scope MojoGrimoire.Elab.OpenMust.block_scope MojoGrimoire.Elab.OpenMust.step_scope
*Theorem.* The summary and its count depend on the assigned parts and
the variables that die field by field. Both stay the same across a
reference binding. The summary of the suffix in the scope after any
statement therefore suffices for the step back over that statement.
:::

:::readable MojoGrimoire.Elab.OpenMust.retain MojoGrimoire.Elab.OpenMust.retain_eq MojoGrimoire.Elab.mustWriteBlock_members MojoGrimoire.Elab.retained_members
*Theorem.* Which parts a statement retains depends only on membership
among the writes of the suffix and the live slots. Testing the defined
parts against the summary preserves the exact list of retained parts,
including its order and any repeated entries.
:::

```pins
MojoGrimoire.Elab.Counted 15471686528572711104

MojoGrimoire.Elab.Counted.any 18165883902943632329

MojoGrimoire.Elab.Counted.any_value 7323387613893030602

MojoGrimoire.Elab.Counted.contains 2826950029833823868

MojoGrimoire.Elab.Counted.contains_value 7039206555542838255

MojoGrimoire.Elab.Counted.bound 1020316712116365754

MojoGrimoire.Elab.Counted.bound_value 14438005600563543228

MojoGrimoire.Elab.Counted.filter 12473819782713897763

MojoGrimoire.Elab.Counted.filter_value 4861166483105691238

MojoGrimoire.Elab.Counted.prepend 4881009670244283025

MojoGrimoire.Elab.Counted.prepend_value 4829444248822352256

MojoGrimoire.Elab.OpenMust 15873138390398410131

MojoGrimoire.Elab.OpenMust.slot 914719179518417813

MojoGrimoire.Elab.OpenMust.slot_value 13475067088813067441

MojoGrimoire.Elab.OpenMust.assignment 6561609563726451129

MojoGrimoire.Elab.OpenMust.assignment_mem 7676768272783453157

MojoGrimoire.Elab.OpenMust.step 9626983834007084450

MojoGrimoire.Elab.OpenMust.stmt 5481126830081675970

MojoGrimoire.Elab.OpenMust.block 8401726301228295504

MojoGrimoire.Elab.OpenMust.query 15209607980963174880

MojoGrimoire.Elab.OpenMust.query_value 10166769160253342585

MojoGrimoire.Elab.OpenMust.stmt_mem 11559232247396058139

MojoGrimoire.Elab.OpenMust.block_mem 14773418479690093170

MojoGrimoire.Elab.OpenMust.query_mem 3615704607158189762

MojoGrimoire.Elab.OpenMust.stmt_scope 3122056796311401721

MojoGrimoire.Elab.OpenMust.block_scope 3237965054772771491

MojoGrimoire.Elab.OpenMust.step_scope 9389846941969173299

MojoGrimoire.Elab.OpenMust.retain 398359012628658456

MojoGrimoire.Elab.OpenMust.retain_eq 15981463535731571436

MojoGrimoire.Elab.mustWriteBlock_members 6544749670547686531

MojoGrimoire.Elab.retained_members 529075585227402987
```
