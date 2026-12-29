# Current decisions on reachability during instantiation

This page continues [the order of errors](semantics-error-order.md#the-order-of-the-instantiation-phase)
with the calls that instantiate a body.

Only calls reached from `main` instantiate a body (#264). Within a body
the model omits the arm that a constant `if` test rules out, the body of
a constant-false loop and code after an unconditional exit. A loop whose
test is always true can end only at a reachable `break` of its own.
An unknown test keeps both edges. The condition itself is checked in
full, but for the right operand of `and` or `or` after a literal that decides
the result (#346). The human ruled on 2026-12-20 that the model follows the
compiler there: at every level it instantiates nothing in that operand, in a
condition or anywhere else (`MojoGrimoire.Check.shortCircuit`,
`tests/sweep/constant-tests/`). The type and flow
passes still visit every body. Within each one the
[flow checks](semantics-loop-exits.md#reachable-flow-paths) skip paths
ruled out by literal tests, including a skipped logical operand (#265).

The pin agrees at the default level and at `-O0` on uncalled bodies,
branches ruled out by literals or comparisons and code after a `return`.
The same rule applies to the errors of a body and those of a call,
including a list's negative constant index (`order/inst_reach_*`).

## The statements that run

`MojoGrimoire.Check.instBlock` walks an elaborated body on demand. The
condition's `flowLiteral` gives the known result of a test of literals,
including `1 > 2`. A variable that happens to hold `False` has no such
result, and neither has `True and False`. For that case the pin may omit an error at the default level
and report it at `-O0`, a compiler bug (D-0014).

A branch keeps its events. Only the arms that can reach the next
statement contribute to the values still held there. A `return`,
`break` or `continue` cuts off that path. The walk remembers a reachable
`break` even if another path returns, and consumes it at the nearest
loop. It needs no second iteration to find the body's calls.

## Destructor calls

A simple statement and the drops of its operands form one site
(`withDropStmt`). In particular, a `return` cuts off the next statement
only after its own operands have been considered. The frame destroys
any owned values it still holds, such as `d` in `return d.n`. A slot
declared but never filled holds nothing to destroy.

At instantiation, `stmtDrops` collects the drops of each operand before
those of its enclosing operation (#305). The three equalities in
`Check.Quick.Drops` for `placeDrops`, `exprDrops` and `exprsDrops` let each
walk take the later drops as a suffix, preserving order and repetitions
before `keptDrops` removes the hidden names. `MojoGrimoireTest.Check.DropOrder`
measures allocations on declarations with nested calls. Repeated append
can reuse list cells while traversing them many times, so the test also
follows the compiled calls from `withDropStmt` through `stmtDrops` to all
three suffix walks. The original walks in `Check.Change` serve as negative
controls.

At instantiation, `Check.Quick.LocalDrops` records calls for borrowed
temporaries before the named drops of the initializer (#2484, #305).
This is the order of recording. Instantiation follows the calls last
first. At execution, `finishCall` destroys the early group of named
operands before the borrowed temporaries and the late group after them.

After the leading statement or condition and its temporary calls, eight
or fewer drops use the ordinary walk, as in `tableFor`. For longer lists,
`required` collects the distinct names of strict variable drops. Starting
with the innermost binding, `cutScope` removes each name from this set
at its first match and stops as soon as the set is empty. Only that
prefix needs an index. The rest of the scope stays shared, even when
one name occurs many times among the drops.

Each strict drop of an owned variable sees its most recent state and
records its own destructor call, if any. Only the final replacement
for each name needs writing back. One pass over the prefix consumes
each replacement at its first match, leaving shadowed bindings alone.
If any drop names a field, an alias, a missing binding or any other
unsupported place, the entire list runs from the state before its first
drop. No speculative call survives.

`LocalDrops.applyEdits_find` and `applyEdits_insert` establish that lookup
and replacement agree with successive updates. `walk_eq_append` shows
that a successful walk over a prefix leaves any suffix unchanged.
`cutScope_join` and `batch_eq` connect that result to the original scope.
`LocalDrops.sites_eq` and `tail_drops_eq` give the ordinary result, including
the first error and the complete state on success, for statements and
conditions.

`MojoGrimoireTest.Check.DropOrder` measures allocations as the scope
and number of drops double together. It also holds nine drops at the
front, of nine distinct names or one repeated name, while growing only
the suffix. It compares these with indexing and updating the whole
scope. List scans may allocate nothing, so the test also checks which
branch runs, follows the compiled calls from `instBody` to `applyEdits`
and checks that neither the batch nor the prefix search takes a length.

A destructor can also be reached without a named value to drop.
Discarding `D(1)`, passing it
to a borrowing parameter or discarding `List[D]()` instantiates the
destructor of `D` on the pin at both levels. The instantiation walk
records these temporary results too (`instTemporary`). A place or a
reference result creates no such value, and an owned argument passes
its destruction to the callee.

## Comparison calls

A reachable call of derived equality instantiates the field comparisons
of its struct. A search instantiates the element comparison, even if the
sequence happens to be empty. Searching a list also requires copyable
elements at instantiation; comparing it as a field does not (#1397). In a search, a
failure in the element comparison takes precedence over that iteration
constraint (`rejected/equatable_search_field`). The rules and
overrides are in [comparison traits](semantics-comparison-traits.md)
(#194, #1178).
