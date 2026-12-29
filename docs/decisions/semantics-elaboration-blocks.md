# Current decisions on destruction through a block

This continues [ASAP elaboration](semantics-elaboration.md#asap-elaboration).

A local slot takes its position from its first declaration. If a
declaration repeats a name or takes a copy out of a hidden tuple, its
position can change. Otherwise the rest of the block inherits the same
positions. `BlockPlan.order_eq` gives the original ordering of all slots,
including the parts of each slot and the parts without a declared root.
The latter precede the declared slots. Each occurrence has a position,
even if several places are equal.

A scope indexes the first binding of each name separately for types,
aliases, expanded origins and direct targets (#971). Prepending a binding
replaces only its path of UTF-8 bytes. The two arms share the incoming
tables. Each table carries the list it describes. Shared lists compare
equal at once, as do the old list and the tail after a declaration.
Keep the actual new head cell when refreshing a table. Reconstructing an
equal list would force a structural comparison at every read. A changed
list, for example after expanding a pointer to any origin, can require a
fresh table. A stale table always falls back to the ordered search
(`BlockTable.lookup_eq`).

`slotsOf_eq_indexed` and `scopeAfter_eq_indexed` keep those tables with
the slots. Before collecting call origins, `elabFun` refreshes the
parameter table against `bodyEnv` once (`refreshed_eq`). Even when
their entries agree, the two lists can occupy different cells.
The result binding then extends the environment at the end.
`BlockPlan.body` indexes the full environment once before building the
liveness tree and shares that scope with `BlockPlan.prepared`. Each
leading loop gives its body the incoming scope. Refreshing only the
continuation would rebuild the same table at every depth. A standalone
`BlockPlan.run` still seeds its own entry scope.

A direct reference and the mode of a variable operand of a binary test
use the first type (`refSlots_eq_bound`). Reads and stores resolve the
same alias, target and held slots. A store through an alias can select
its overlap rule directly (`BlockPlan.splitVariable_eq`).

Without assigned parts, a declaration or variable store removes the
slots it defines before adding its uses. A binding, discard or print
adds only uses. `LiveLayers` keeps those changes in order. The latest
mark for the exact place answers a membership query. Reading the
layers hides earlier marks only after emitting a whole group, so two
equal occurrences in that group survive together.

A store through a reference can still split the releases around a
copy. A test orders its last reads ahead of other releases on each
edge. Select the dying occurrences first and preserve their relative
order in each group. A binary operation on two immediate operands can
find the releases from membership alone when both operands run. So
can a call with immediate arguments, including a constructor applied
to literals. No nested operation there needs the live list at the load.

A print of immediate operands keeps the layers. For other prints,
read the ordered continuation once. Use that list both for the
arguments and to start a fresh layer before adding the print's uses.
Otherwise each earlier print would visit every later layer, even
when no slots are live.

At a control edge or a step that needs the ordinary rule, read the
ordered list in full. This includes a step with assigned parts, a
store to an indexed place, or a call with a nested operation. Protected
bodies and cleanups keep the pass over all their ways out.
`BlockPlan.prepared_eq` and `BlockPlan.run_eq` preserve the full result
of `passBlock` for any input trees, including the order and repetitions
of live slots. `elabBody_eq_indexed` installs this traversal for bodies
and preserves the exact explicit program.

`MojoGrimoireTest.Elab.IndexedBlock` measures the indexed work in
`BlockPlan.body` on nested loops and delayed reference stores, both
straight through and inside a branch (#971), and constructor calls
followed by reads (#993). It compares these cases with a lower bound
on the old ownership scans. It also doubles the number of statements
in a block of `print(rd(1))` with no live slots. The counts include
constructing and reading the ownership and live indexes and materializing
the layers. They do not bound the cost of the summary trees, type and
alias searches, or the work inside the ordinary rules.
Repeatedly reading a wide continuation can still cost
more than linear time. The growing operand lists of nested calls are
a separate concern ([nested calls](semantics-references-invalidation.md#nested-calls),
#305).

`MojoGrimoireTest.Elab.BlockScope` counts the scope operations separately.
It measures updating the type table and reading an outer name at each
loop depth. For delayed bindings it measures resolving each variable,
adding reference types and aliases, and probing the stores and the two
absent aliases at each final read. It counts bytes and edges visited
by the table operations against list cells through the first match.
It excludes list validity checks, other passes and ordinary lookups
for indirect expressions.

For nested leading loops with as many parameters as loops, the test
counts the initial tables and one liveness refresh per depth. It compares
allocations in `elabFun` with those in the liveness tree alone
when the incoming table lacks the result. A check of the compiled
callers ties the scope updates and indexed reads to the traversal,
since a list search returns the same answer.

Marking late reads and naming temporaries start each statement with
empty slots. They carry just the first types from statement to statement
(`BlockPreparation.advance_eq`). Both arms start with the same types,
while the temporary counter passes from the first to the second.
`markBlock_eq_marked` and `namedTemps_eq_named` preserve both walks,
including the uses after a call that never returns.

## Later writes

`LaterWrites` finds later replacements from each block's end
(#1004, #971). Reference bindings leave summaries open. Queries keep
distinct proper parts in a hash set after the first, omitting
inherited writes on fallthrough. A masked hit therefore answers
false without asking the enclosing block again. Branches index
only the prefix needed and pass on distinct writes.
Leading branches and loops defer summaries, including path searches
for cases and `while True` (`PathWork`). Theorem `elabBlockTree_eq_pass`
preserves the ordered live slots, statements and full list of writes.

The assigned parts stay fixed across statements, including reference
bindings. `LaterWrites.block` prepares one path index and shares it
with both arms, loop bodies and the separate searches for ways out.
With at most two parts or at most two simple statements, direct searches
suffice. An initialized declaration reads all entries for its name.

`OpenMust.slotWith` settles whole variables and direct fields of a
fieldwise parameter first, then excludes indexed places. Only the
remaining places ask whether an assigned part has the same path.
`Flat.slot_value` equates a nonempty terminal with that search in
the slot rule (#2485). Equal paths can still denote different places.
A store to a slot writes its target once and uses the same path to read
all strict descendants. Every bucket keeps input order, including
duplicates (`Flat.select_value`, `Flat.assignment_value`).

`MojoGrimoireTest.Elab.AssignedSelection` counts the traversal, including
construction, on distinct declarations followed by stores in both arms
and on sibling fields of a fieldwise parameter with repeated children.
For two stores to each of n ordinary sibling fields, the former
membership searches alone visited n(n+1) parts. A second test forces
case and loop summaries for fields with children but no terminal.
The compiled callers connect these selections to `BlockPlan.body`.
The measurements do not cover the separate cost of statement elaboration
or bound the number of matching parts a statement can read.
