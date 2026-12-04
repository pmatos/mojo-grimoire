# Destruction in the type pass

These results hold in a quiet state (`TypeCleanup.Silent`) outside the
instantiation phase. A state is quiet when its point is unreachable, or
when the type phase runs without every check on. In reachable code, a
sub-check that turns every check on, such as the one for an `Int`
element, is not quiet. In a quiet state, ownership history never rejects
a strict or conditional destruction of a typed, writable root or named
field that is not a local reference (`TypeCleanup.silent_drop`). Any
sequence of such strict destructions, repeats included, keeps every
visible declared type and access mode in both directions. Only variable
records change (`TypeCleanup.end_schedule`).

The read and copy results relate a source check in one state to a check
in another state, which keeps every visible declaration of the first and
may add bindings (`Extends`). So they chain after earlier destructions.
An accepted source read of a field path, by value or through a local
reference, gives its original type after such a sequence when the
implicit-copy setting agrees (`TypeCleanup.after_releases`). An
accepted explicit copy of a field path keeps its type unchanged in the
other state (`TypeCleanup.copy_read`). So does its actual last-use
transformation (`TypeCleanup.copy_fields`, #38), when its last-use
storage is destructible in the target state. That storage is the owned
slots of the copied place that are not live after the copy.

`TypeCleanup.wrapped_operation` covers non-binary operations, and calls
only with an empty before-call schedule. Several cases remain in #38:

- binary and short-circuit operations;
- non-empty before-call schedules with their in-place replacement;
- destruction through a local reference;
- conditional destructions in a schedule;
- arbitrary subexpressions and statements;
- the reachable flow analogue, which needs initialization and lifetime
  facts.
