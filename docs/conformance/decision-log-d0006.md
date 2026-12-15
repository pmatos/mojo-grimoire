# D-0006 in detail: a struct cycle through a list, rejected as non-'Deinitable'

This page holds the full entry of
[D-0006](decision-log.md#d-0006-a-struct-cycle-through-a-list-rejected-as-non-deinitable),
whose summary stays in the decision log, so that the log stays within the
file-size budget (ADR-2026-11-15-1901). It was moved out of the log on
2026-11-21, with each field of the entry as a section.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-19; resolved 2026-12-14 at the move to the nightly
  1.4.0.dev2026121305 (#1394)
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  reproduces unchanged on the nightly pinned by D-0007
- Programs: ten under `tests/conformance/rejected/`, listed
  [below](#programs).
- Compiler: rejects a struct on a cycle of fields whose edges are lists
  and arrays only, such as `struct Node: var children: List[Node]`, with
  "has non-'Deinitable' type", and accepts some of these cycles when
  structs on it have a `__deinit__` ([detail](#compiler)).
- Model: accepts every struct cycle with a list edge, and rejects every
  cycle with no list edge (`recursiveStruct`).
- Classification: compiler bug, ruled by the human on 2026-11-19 (#136),
  provisional.
- Decision and rationale: the fixed compiler accepts every struct cycle
  with at least one list edge, since a list field has a fixed size
  ([detail](#decision-and-rationale)).
- Upstream report: modular/modular#7398 and modular/modular#7290, filed by
  others; the nightly 1.4.0.dev2026121305 fixes the bug
  ([detail](#resolved-at-the-move-to-140dev2026121305)).

## Date

2026-11-19

## Mojo release and commit

1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
reproduces unchanged on the nightly 1.3.0.dev2026111905, pinned by D-0007

## Programs

Under `tests/conformance/rejected/`: `recursive_list_field`, `recursive_list_cycle`,
`recursive_list_array_cycle`, `recursive_list_cycle_beside_mixed`,
`recursive_cycle_and_list_of_self`, `list_cycle_beside_self_loop_deinit`,
`list_of_self_deinit_off_cycle`, `list_of_arrays_cycle_deinit` and
`array_of_lists_cycle_deinit`. The tenth, `recursive_list_self_type`,
spells the field and the initializer of `recursive_list_field` with
`List[Self]`. The human confirmed on 2026-12-01 that this spelling
belongs here too ([#203](https://github.com/pmatos/mojo-grimoire/issues/203#issuecomment-7315297463)).

## Compiler

Rejects a struct on a cycle of fields whose edges are lists
and arrays only, such as `struct Node: var children: List[Node]`, with
"field 'children' has non-'Deinitable' type 'List[Node]'". It accepts
the same cycle when some structs on it have a `__deinit__` of their own,
but not always: it still rejects it when a struct on the cycle with no
`__deinit__` holds a list of itself, or is held through two containers,
`List[Array[B, 1]]` or `Array[List[B], 1]`, by one that has one. The
`__deinit__` forms that it accepts are in `tests/conformance/structs/`,
from `list_of_self_deinit` to `array_of_lists_cycle_both_deinit`. A
cycle with a by-value edge and a list edge is accepted (D-0004 aside),
and a cycle with no list edge, of by-value or array fields, is rejected,
with or without `__deinit__`. The nightlies 1.3.0.dev2026111705 and
1.3.0.dev2026111905, checked on 2026-11-19, give the same results.

## Model

Accepts every struct cycle with a list edge, with or without
`__deinit__`, and rejects every cycle with no list edge
(`recursiveStruct`). All ten programs run. Given an empty
`__deinit__` on each struct, the workaround of modular/modular#7398,
1.2.0 compiles the original nine and prints what the model prints.
On the pinned nightly the `Self` spelling gives the same error naming
`List[Node]`. The model prints `0`, as does the pinned nightly with an
empty destructor (`structs/self_type_list_deinit`).

## Classification

Compiler bug, ruled by the human on 2026-11-19 (#136).
The ruling is provisional until the human has discussed it with Modular.

## Decision and rationale

The fixed compiler accepts every struct cycle
with at least one list edge. The manual bases the ban on recursive
structs on layout, and a list field has a fixed size. Modular tracks the
rejection as modular/modular#7398, triaged by the Mojo compiler team:
the synthesized `__deinit__` rejects a struct that holds itself through
a conditionally `Deinitable` type, and a user-written `__deinit__` works
around it. modular/modular#7290 reports a struct that cannot hold a
`List` of itself. The D-0004 form with `B` declared first fails with the
same message, probably from the same cause.

## Resolved at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 accepts every cycle with a list edge that
the suite holds, with or without a `__deinit__`, as the model does, and
`known.json` no longer lists its programs (#1392, #1394). Its release
notes for Mojo 1.3.0 record the fix. It still rejects a cycle of arrays,
after the struct's members, and a `@fieldwise_init` struct whose field
leads back, not through a list, to a struct that waits for it, with
"cannot synthesize fieldwise init because field … has non-copyable and
non-movable type"; the model follows it
([conformance-classes-structs.md](../decisions/conformance-classes-structs.md#cycles-of-structs)).

## Upstream report

Modular/modular#7398 and modular/modular#7290, filed by
others; no new report is needed, since the nightly 1.4.0.dev2026121305
fixes the bug.
