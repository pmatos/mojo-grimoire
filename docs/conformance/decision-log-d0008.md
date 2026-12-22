# D-0008 in detail: a range whose start and end lie 2^63 apart aborts (provisional)

This page holds the full entry of
[D-0008](decision-log.md#d-0008-a-range-whose-start-and-end-lie-263-apart-aborts-provisional),
whose summary stays in the decision log, so that the log stays within the
file-size budget (ADR-2026-11-15-1901). It was moved out of the log on
2026-11-21, with each field of the entry as a section.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-19
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007); 1.2.0
  (527d069ee11a41ac5320af1f9402db0a66b2b868) aborts the same way
- Programs: none in the suite; `#guard` tests in
  `lean/MojoGrimoireTest/Parse/ListRange.lean` pin the cases
  ([why](#programs)).
- Compiler: `List[Int](range(start, end, step))` aborts at run time when
  the range is not empty and `start - end` is ±2^63, such as
  `range(-1, Int.MAX, Int.MAX)` ([detail](#compiler)).
- Model: builds the plain list, `[-1, 9223372036854775806]` for
  `range(-1, Int.MAX, Int.MAX)`.
- Classification: compiler bug, ruled by the human on 2026-11-19 (#121),
  provisional.
- Decision and rationale: the fixed compiler builds the range's elements,
  none of which overflows; only the reserved size does
  ([detail](#decision-and-rationale)).
- Upstream report: not filed; [the draft](compiler-bugs/d0008.json)
  awaits the human.

On 2026-12-16 the human extended D-0008 to explicit lengths that
fit in `Int` (#239). On 1.4.0.dev2026121305 (bc7fccf2) the suite
records two examples. In `ranges/length_wide` the compiler gives
1, −1, 1, 0 where the remaining counts are 3, 2, 1, 0. In
`ranges/length_after_step` it gives 2 and 3 where the remaining
counts are `Int.MAX` and `Int.MAX - 1`. Larger counts still await a ruling.

## Date

2026-11-19 for list construction. Extended on 2026-12-16 to explicit
lengths that fit in `Int` (#239).

## Mojo release and commit

Nightly 1.3.0.dev2026111905 (D-0007); 1.2.0
(527d069ee11a41ac5320af1f9402db0a66b2b868) aborts the same way

The explicit length observations use 1.4.0.dev2026121305 (bc7fccf2).

## Programs

For list construction there is no suite program. The runtime writes the abort on standard
output, and `scripts/conformance.py` records it as a printed line, with
the first line of the stack trace, which holds an address and a local
path, as the failure's detail. So the cases are pinned by `#guard` tests
in `lean/MojoGrimoireTest/Parse/ListRange.lean`, and the reproducer is
`print("before")` followed by
`print(List[Int](range(-1, 9223372036854775807, 9223372036854775807)))`.

The suite records the explicit calls in
[`ranges/length_wide`](../../tests/conformance/ranges/length_wide.mojo)
and [`ranges/length_after_step`](../../tests/conformance/ranges/length_after_step.mojo).
The tests in `lean/MojoGrimoireTest/Parse/RangeLengths.lean` check the
corrected counts.

## Compiler

`List[Int](range(start, end, step))` aborts at run time when
the range is not empty and `start - end` is ±2^63, such as
`range(-1, Int.MAX, Int.MAX)` or `range(0, Int.MIN, Int.MIN)`, with
``ABORT: Mojo/stdlib/std/memory/alloc.mojo:1021:18: Layout: `length`
must be >= 0`` (1.2.0: `alloc.mojo:888:14: alloc: Layout.count() must be
>= 0`). Lines printed before it are kept. At `10c54f6f5b` the
initializer of `List` from an iterable reserves the lower bound that
`bounds()` gives (`std/collections/list.mojo:548`), which
`_StridedRange._signed_count` computes from `abs(start - end)`
(`std/builtin/range.mojo:371`). That difference wraps to `Int.MIN`, the
count comes out negative, and the allocation aborts. The elements, from
`__next__`, are right, and every neighbour that does not abort, such as
`range(Int.MIN, Int.MAX, Int.MAX)`, gives the plain list. The boundary
is exact: a span above 2^63, as in `range(Int.MIN, Int.MAX, 2^62)`,
wraps to a small positive count, which only under-reserves, and builds
the right list (`lists/range_wide`). A `TODO` there
names the wrap, tracked internally as MSTDL-3087.

On the 1.4 pin, both `len(r)` and `r.__len__()` can expose the same
intermediate overflow directly. Let `m` be `Int.MIN` and `M` be `Int.MAX`.
Both suite examples give the same incorrect lengths at all four
optimization levels and with
`ASSERT=all` ([live traversal](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7761403877)).

- `range(m, M, M)` yields `m`, −1 and `M - 1` from three calls to `next`.
  The reported lengths before any step and after each step are 1, −1, 1, 0.
- `range(M, m, -2)` yields `M` and `M - 2` first. The program asks for
  the length only after each of those two steps. The answers are 2 and 3.

At the default level and `-O0`, with the endpoints of `Int8`, `Int16`
or `Int32` in ascending order, the two-argument range gives −1. An
explicit stride of one gives 255, 65535 or 4294967295 respectively.

A list built from such a range aborts as well, since it reserves the
wrapped length. On 2026-12-22 `List[Int8](range(Int8(-100), Int8(100)))`
gave the abort above at both levels, with a `len` of −56, and so did
`List[Int16](range(Int16(-20000), Int16(20000)))`. The abort starts at 128
elements for `Int8`. A loop over either range visits every element.

The [signed count at 83397341b8](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/builtin/range.mojo#L349-L375)
still names MSTDL-3087. Its conversion to `Int` before subtraction
protects the smaller signed types in the strided case. A distance
between two `Int` values can still overflow.

## Model

Builds the plain list, `[-1, 9223372036854775806]` for
`range(-1, Int.MAX, Int.MAX)`, so the reproducer prints `before` and
that list.

For either explicit spelling the model counts from the live fields
with mathematical integers. The two suite programs give lengths
3, 2, 1, 0 and `M`, `M - 1`, respectively. The same rule gives
255, 65535 and 4294967295 for both forms of the narrower examples,
and the exact count for the wider types (#1331). The tests in
`lean/MojoGrimoireTest/Parse/TypedRanges.lean` check them, with the list
of the 255 `Int8`s.

## Classification

Compiler bug, ruled by the human on 2026-11-19 (#121) and
[extended on 2026-12-16](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764005689).
The ruling is provisional, until the human has discussed it with
Modular.

## Decision and rationale

The fixed compiler builds the range's elements,
each of which lies between `start` and `end`, so no element overflows;
only the reserved size does. The model builds the list that unbounded
arithmetic gives, as for every range that does not abort.

The complete traversal of the first program witnesses all three
elements. For the second, the initial distance is 2⁶⁴ − 1. One step
leaves 2⁶⁴ − 3 units to cover in steps of two, hence exactly `M`
elements when rounding up. Both answers fit in `Int`. The library's
own count description and overflow note support using these exact
counts. Explicit requests above `Int.MAX`
[await discussion with Modular](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764701447)
and have no ruling under D-0008.

## Upstream report

Not filed yet. [The draft](compiler-bugs/d0008.json) awaits the human's
approval; once it is filed, its link goes in that record.
