# Feature: when a value is destroyed

A feature of the rule loop (#1592)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

A value dies right after the last step that uses it (in the order of the operand-order feature). A struct whose fields were partly moved or assigned dies field by field. Where paths split and only some move or assign a part, the other paths destroy that part where the paths split. The same holds for `self` in `__init__` and for a `deinit self`.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

- `a_int_elem_owners`: `print(w.n[d.v])`, where `w` and `d` die once
  the element of an `Int` is read. The owner of the base dies before the
  owner of the index. Found in the review of the first step-4 PR of the
  operand-order feature (#1582).

## Folded issues

- #156, Accept a struct built field by field and wholly moved out on one path, assigned whole on the other: `i156_1`, `i156_2`
- #162, Destroy the self of __init__ after its last use before it is assigned whole: `i162`
- #249, Copy a returned local variable and destroy it, as the compiler does: `i249`
- #673, interp: destroy the old self after its last use inside a returned expression: `i673`
- #798, Destroy a field kept on one branch at its last use when the other branch moves it out: `i798`
- #800, Reject a replaced field that dies out of the middle of a value another path assigns whole: `i800`
- #918, Destroy the old value of a deinit self assigned whole before any use at entry: `i918`
- #1002, Accept moving a refilled part out of a field of a deinit self as the compiler does: `i1002`
- #1141, Handle whole replacement after overwriting and moving the only initialized field: `i1141_1`, `i1141_2`
- #1186, Destroy a var parameter in a reference's origin at its last use, as the compiler does: `i1186`
- #1254, Destroy the values of a literal in the order of their last read: `i1254`
- #1573, Destroy a field once when one branch reads it into an element and the other assigns it: `i1573.mojo.held`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`, moved here from the operand-order feature (#1582) on 2026-12-18, as it is about the order of two deaths at one point
- #1578, Destroy the rest of a variable whose assigned field dies inside a larger expression: `i1578.mojo.held`
- #1587, Reject a store to a field of a value that was never initialized: `i1587`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
