# Feature: raising as a path out

A feature of the rule loop (#1593)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

Every call that can raise is also an edge to the enclosing handler or out of the function. On that edge, every live value, temporaries of earlier arguments included, is destroyed, newest first, and the flow checks (moved, uninitialized) follow the edge. A handler whose `try` body cannot raise never runs.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #1462, Track moved values and mutable parameters across raises and handlers: `i1462`
- #1477, Retain a struct for the next iteration after a caught exception: `i1477`
- #1489, Destroy an earlier argument temporary when a later argument raises: `i1489`
- #1542, Keep a struct whole when the value assigned to one of its elements raises: `i1542`
- #1570, Ignore a handler whose try body cannot raise: `i1570_1`, `i1570_2`
- #1571, Destroy locals in reverse order when a call's error leaves the function: `i1571`
- #1575, Destroy a value where the paths of a try body to its handler part: `i1575.mojo.held`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.

## Disagreements found later

- `callee_temp_arg`: a temporary argument of a call is destroyed when
  the callee raises, before the handler runs. Found in the review of the
  late getters passed `mut` (#1582).
