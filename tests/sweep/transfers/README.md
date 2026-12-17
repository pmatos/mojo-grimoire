# Feature: copy, move or borrow

A feature of the rule loop (#1594)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

What passing or binding a value does is decided by the parameter's convention and the value's type: `var` copies or moves, `read`/`mut`/`ref` borrow, a `^` to a parameter that does not own the value only borrows, the last copy of a register-passable value is a move, and a reference may not alias another argument passed mutably.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #124, Bind ref r = e to a temporary when e is a value, as the compiler does: `i124`
- #658, Follow the compiler on deinit arguments in calls and on initializers: no whole program; its examples are still to be written as probes
- #758, Record a typed literal's element transfers as moved: `i758_1`, `i758_2`
- #1010, Assign through a call that returns a reference: no whole program; its examples are still to be written as probes
- #1034, A list's unsafe_get with a 'not' index on an Int __bool__ is a copy, not a reference: `i1034`
- #1187, Call a reference function as a statement without copying, as the compiler does: `i1187`
- #1192, Check overlapping print arguments read through a reference with mutable origins: `i1192`
- #1204, Accept ref [self] on a deinit self method, as the compiler does: `i1204`
- #1272, Reject an argument moved into a call that builds its result inside that argument: `i1272`
- #1303, Reject a list literal that moves a place holding its destination: `i1303`
- #1412, Borrow a transfer passed to a parameter that does not own it: `i1412.mojo.held`
- #1525, Accept a standalone reference call on the sole lane of an Int: `i1525`
- #1549, Move a register-passable value at its last copy instead of destroying it: `i1549`
- #1559, Borrow a transferred register-passable value in a fieldwise construction: `i1559`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
