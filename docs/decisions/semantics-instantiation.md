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
