# D-0002 in detail: a store into a list element after a call that grows the list

This page holds the full entry of
[D-0002](decision-log.md#d-0002-a-store-into-a-list-element-after-a-call-that-grows-the-list),
whose summary stays in the decision log, so that the log stays within the
file-size budget (ADR-2026-11-15-1901). It was moved out of the log on
2026-11-21, with each field of the entry as a section.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-16;
  retired 2026-12-14 at the move to the nightly 1.4.0.dev2026121305 (#1396)
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  reproduces unchanged on the nightly pinned by D-0007
- Program: `tests/conformance/lists/store_after_grow.mojo`
- Compiler: `xs[0] = bump(xs)`, where `bump` appends to `xs`, locates the
  element before the call and stores into a stale buffer, printing `1 3`
  ([detail](#compiler)).
- Model: evaluates the index and checks it against the list before the
  call, as the compiler does, then locates the element again once the
  value is evaluated, so it prints `5 3`; the shrinking and `ref` forms
  are [below](#model).
- Classification: compiler bug, ruled by the human on 2026-11-16 (#57).
- Decision and rationale: the model keeps its behaviour, since the
  compiler's store writes to memory the list no longer owns
  ([detail](#decision-and-rationale)).
- Upstream report: none needed, since the nightly 1.4.0.dev2026121305
  rejects the program ([detail](#retired-at-the-move-to-140dev2026121305)).

## Date

2026-11-16

## Mojo release and commit

1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
reproduces unchanged on the nightly 1.3.0.dev2026111905, pinned by D-0007

## Program

`tests/conformance/lists/store_after_grow.mojo`

## Compiler

Accepts `xs[0] = bump(xs)`, where `bump` appends to `xs` and
returns 5, and prints `1 3`. It locates `xs[0]` before it evaluates the
call, the call grows the list, and the store lands in a stale element, in
the buffer that the append replaced when it reallocated. When the list has capacity reserved
beforehand, so the append does not reallocate, the same program prints
`5 3`. When the call shrinks the list instead, as in
`xs[1] = shrink(xs)` where `shrink` pops twice from `[1, 2, 3]`, the
compiler stores past the new length with no error. The `ref` form,
`ref e = xs[0]; e = grow(xs)`, is accepted too, and its store also misses
the list.

## Model

Evaluates the index and checks it against the list before the call, as the
compiler does (#205), then locates the element again once the value is
evaluated and stores there, so `store_after_grow` prints `5 3`, and the
shrink case fails at run time with `indexOutOfBounds`. An index that only
the grown list holds, as in `xs[2] = grow(xs)` on a list of two, stops
the run before the call, as the compiler does
(`tests/conformance/lists/store_grow_at_length.mojo`). The `ref` form is rejected
(`invalidatedReference`): the call invalidates `e` before the store, and
running it could leave the interpreter stuck when the call shrinks the
list, since `e` would name an element that no longer exists.

## Classification

Compiler bug, ruled by the human on 2026-11-16 (#57).

## Decision and rationale

The model keeps its behaviour. A store into a
stale element writes to memory the list no longer owns, and whether the
store is lost depends on whether the call happened to reallocate the
list's buffer.

## Upstream report

None needed, since the nightly 1.4.0.dev2026121305 rejects the program.
The draft stays in [its record](compiler-bugs/d0002.json), unfiled.

## Retired at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 rejects the reproducer, "use of
invalidated interior reference 'xs["element"]'", so the store into a
stale buffer is gone. The human ruled on 2026-12-14 that this rejection
is the language (#1393), and the model follows it: an assignment whose
value changes the list that holds the destination is
`invalidatedReference` (#1396). `known.json` no longer lists its
programs.
