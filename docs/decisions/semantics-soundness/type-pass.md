# Destruction in the type pass

These results hold in a quiet state (`TypeCleanup.Silent`) outside the
instantiation phase: either the point is unreachable, or the type phase
runs without every check on. A sub-check that turns every check on, such
as the one for an `Int` element, is not quiet. In a quiet state,
ownership history never rejects a strict or conditional destruction of a
typed, writable root or named field. Any sequence of such destructions,
repeats included, keeps every visible declared type and access mode in
both directions; only variable records change (`TypeCleanup.end_schedule`).

Each result relates a source check in one state to the elaborated check
in another state with the same visible declarations (`Extends`), so they
chain after earlier destructions. An accepted source read of a field path,
by value or through a local reference, gives its original type after such
a sequence when the implicit-copy setting agrees
(`TypeCleanup.after_releases`). An accepted explicit copy of a field path
also keeps its type (`TypeCleanup.copy_read`). So does its actual last-use
transformation, when every owned location of the context is such storage
in the target state (`TypeCleanup.copy_fields`, #38). That hypothesis is
not yet derived from the function's entry state.

`TypeCleanup.wrapped_operation` covers non-binary operations, and calls
only with an empty before-call schedule. Binary and short-circuit
operations, non-empty before-call schedules with their in-place
replacement, destruction through a local reference, arbitrary
subexpressions and statements, and the reachable flow analogue, which
needs initialization and lifetime facts, remain in #38.
