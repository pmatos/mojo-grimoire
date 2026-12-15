# D-0019 in detail: a list element built in place before a call that reads its list

This page holds the entry of
[D-0019](decision-log.md#d-0019-a-list-element-built-in-place-before-a-call-that-reads-its-list-provisional),
whose summary is in the decision log.

## Summary

- Date: 2026-12-10;
  retired 2026-12-14 at the move to the nightly 1.4.0.dev2026121305 (#1396)
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: four in `tests/conformance/lists/`
  ([below](#programs)).
- Compiler: in `l[0] = lfirst(l, b)`, where `lfirst` reads the list `l`
  and returns a new value, it destroys `l[0]` before `lfirst` runs, and
  `lfirst` then reads the destroyed element ([below](#compiler)).
- Model: destroys the old element when the new value is stored, after
  the call.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#453),
  provisional.
- Decision and rationale: the fixed compiler destroys the old element
  once the call has read the list, at the store, as the pin does when the
  call is nested in the value or reads another element of the list
  ([evidence](#evidence)). The model did so already.
- Upstream report: none needed, since the nightly 1.4.0.dev2026121305
  rejects the program ([detail](#retired-at-the-move-to-140dev2026121305)).

## Programs

`T` is `ImplicitlyCopyable`; its `__init__` prints `init` and its
`__deinit__` prints `del`, each with its `n`. `lfirst(l: List[T], b: T)`
prints `lfirst`, `l[0].n` and `b.n`, and returns `T(l[0].n + b.n)`.
`tests/conformance/known.json` lists these four programs under D-0019.
They are #453's probes `y_list_read_for_elem`, `y_list_read_for_elem_rev`,
`y_ref_elem_reads_list` and `y_ref_elem_reads_list_rev`, reduced.

| Program, in `tests/conformance/lists/` | Statements |
| --- | --- |
| `assign_element_call_reads_list` | `var b = T(5)`, `var l: List[T] = [T(1), T(2)]`, `l[0] = lfirst(l, b)` |
| `assign_element_call_reads_list_rev` | `var l: List[T] = [T(1), T(2)]`, `var b = T(5)`, `l[1] = lfirst(l, b)` |
| `assign_ref_element_call_reads_list` | `var b = T(5)`, `var l: List[T] = [T(1), T(2)]`, `ref r = l[0]`, `r = lfirst(l, b)` |
| `assign_ref_element_call_reads_list_rev` | `var l: List[T] = [T(1), T(2)]`, `var b = T(5)`, `ref r = l[0]`, `r = lfirst(l, b)` |

[compiler-bugs/d0019.json](compiler-bugs/d0019.json) holds the first in
full, as the reproducer. Two controls, on which the pin and the model
agree, are in the suite too: `assign_element_nested_call_reads_list` and
`assign_element_call_reads_other_element`.

## Compiler

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, each program built with `mojo build` with no flag,
the default, and with `-O0`. The two levels print the same in every row.
Each program then prints the element and `end`.

| Program | Pin prints | Model prints |
| --- | --- | --- |
| `assign_element_call_reads_list` | `init 5`, `init 1`, `init 2`, `del 1`, `lfirst 1 5`, `init 6`, `del 5`, `l 6`, `del 6`, `del 2` | `init 5`, `init 1`, `init 2`, `lfirst 1 5`, `init 6`, `del 5`, `del 1`, `l 6`, `del 6`, `del 2` |
| `assign_element_call_reads_list_rev` | `init 1`, `init 2`, `init 5`, `del 2`, `lfirst 1 5`, `init 6`, `del 5`, `l 6`, `del 1`, `del 6` | `init 1`, `init 2`, `init 5`, `lfirst 1 5`, `init 6`, `del 5`, `del 2`, `l 6`, `del 1`, `del 6` |
| `assign_ref_element_call_reads_list` | `init 5`, `init 1`, `init 2`, `del 1`, `lfirst 1 5`, `init 6`, `del 5`, `l 6`, `del 6`, `del 2` | `init 5`, `init 1`, `init 2`, `lfirst 1 5`, `init 6`, `del 5`, `del 1`, `l 6`, `del 6`, `del 2` |
| `assign_ref_element_call_reads_list_rev` | `init 1`, `init 2`, `init 5`, `del 1`, `lfirst 1 5`, `init 6`, `del 5`, `l 6`, `del 6`, `del 2` | `init 1`, `init 2`, `init 5`, `lfirst 1 5`, `init 6`, `del 5`, `del 1`, `l 6`, `del 6`, `del 2` |

So the pin builds the call's result in the element's place: it destroys
the old element once the call's operands are read, before the call runs,
while the call still borrows the list that holds it. Where the destroyed
element is `l[0]`, the call then reads it, and `lfirst` prints the old
`n`, 1, because the storage still holds it. In `_rev`, which assigns
`l[1]`, the call reads only the live `l[0]`, but the pin still destroys
`l[1]` before the call.

The same happens, at both levels, in these shapes outside the suite,
each with `var b = T(5)` declared first:

| Shape | Pin prints, from the assignment |
| --- | --- |
| a field of an element: `l[0].u = hlfirst(l, b)`, `l: List[H]`, `H` holding `u` and `v` | `del 1`, `hlfirst 1 5`, `init 6`, `del 5` |
| a struct `LH` that holds the list: `q.l[0] = lhfirst(q, b)` | `del 1`, `lhfirst 1 5`, `init 6`, `del 5` |
| a method of that struct: `w.l[0] = w.peek(b)` | `del 1`, `peek 1 5`, `init 6`, `del 5` |
| the list passed `mut`: `def f(mut l: List[T], b: T): l[0] = lfirst(l, b)` | `del 1`, `lfirst 1 5`, `init 6` |

In each, the model prints the call first, then `del 1` at the store.

## Evidence

The pin itself waits for the read in the closest shapes, which the suite
holds as controls:

- When the call that reads the list is nested in the value,
  `l[0] = first(lfirst(l, b), b)` with `first` returning its first
  argument, the pin destroys the element after `lfirst` has read it:
  `lfirst 1 5`, `init 6`, `del 1`, `first 6 5`
  (`assign_element_nested_call_reads_list`).
- When the call reads another element of the list rather than the list,
  `l[0] = first(l[1], b)`, the pin builds nothing in place and destroys
  the old element at the store: `first 2 5`, `del 5`, `del 1`
  (`assign_element_call_reads_other_element`).
- The pin rejects the mirror case, `ref f = l` then `f = g(l[0])`, as
  `argumentExclusivity`, so it treats the element and its list as places
  that may alias (#685).
- Destroying a value and then reading it is the shape of D-0012, which
  the human ruled a bug on 2026-11-21.

So the fixed compiler builds no value in an element's place when the call
reads by reference a place that holds the element, the list or a struct
that holds it, and destroys the old element when the new value is
stored, as in the second control. That is the model's rule
(`buildInPlace`, [semantics-elaboration.md](../decisions/semantics-elaboration.md)),
so the model needs no change.

#685 asks for a ruling on the `ref` form with the same evidence; the
ruling on #453 names that form too.

## Retired at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 rejects the reproducer, "aliasing values
passed immutably to 'l' argument and constructed as a result in 'lfirst'
call", so no destroyed element is read. The human ruled on 2026-12-14
that this rejection is the language (#1393), and the model follows it: a
call that builds its result in place may not borrow, even immutably, a
place whose change invalidates the destination, `argumentExclusivity`
(#1396). `known.json` no longer lists its programs, and the ruling
retires #685, the `ref` form, with it.

## Upstream report

None needed, since the nightly 1.4.0.dev2026121305 rejects the program.
The draft stays in [its record](compiler-bugs/d0019.json), unfiled.
