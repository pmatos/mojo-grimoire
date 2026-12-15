# D-0004 in detail: `@fieldwise_init` inside a cycle of structs through a list

This page holds the full entry of
[D-0004](decision-log.md#d-0004-fieldwiseinit-inside-a-cycle-of-structs-through-a-list),
whose summary stays in the decision log, so that the log stays within the
file-size budget (ADR-2026-11-15-1901). It was moved out of the log on
2026-11-21, with each field of the entry as a section.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-18, reduced 2026-11-19 at the move to the nightly (D-0007);
  resolved 2026-12-14 at the move to the nightly 1.4.0.dev2026121305 (#1394)
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  nightly 1.3.0.dev2026111905 since D-0007
- Program: `tests/conformance/structs/cycle_fieldwise_init_holder_first.mojo`
- Compiler: rejects a cycle of structs through a list when `@fieldwise_init`
  is on the struct that holds the other by value and that struct is
  declared first, with "non-'Deinitable' type"; the hand-written
  initializer compiles ([detail](#compiler)).
- Model: accepts it, as it accepts the hand-written form, and prints `1`.
- Classification: compiler bug, ruled by the human on 2026-11-18 (#47).
- Decision and rationale: the decorator is documented to produce the
  hand-written initializer; the error is probably D-0006's
  ([detail](#decision-and-rationale); what the
  nightly fixed is [there too](#fixed-by-the-nightly)).
- Upstream report: none needed, since the nightly 1.4.0.dev2026121305
  fixes it ([detail](#resolved-at-the-move-to-140dev2026121305)).

## Date

2026-11-18, reduced 2026-11-19 at the move to the nightly (D-0007)

## Mojo release and commit

1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
nightly 1.3.0.dev2026111905 since D-0007

## Program

`tests/conformance/structs/cycle_fieldwise_init_holder_first.mojo`

## Compiler

Accepts a cycle of structs with a list edge and a plain
by-value edge, such as `A` holding a `List[B]` and `B` holding an `A`,
when each initializer is written by hand, in either declaration order
(`structs/cycle_through_list` and `cycle_through_list_holder_first`).
With `@fieldwise_init` on `B`, the struct that holds the other by value,
and `B` declared first, it rejects the program with "field 'bs' has
non-'Deinitable' type 'List[B]'". With `@fieldwise_init` on `A` alone it
compiles (`cycle_fieldwise_init_list_holder`).

## Model

Accepts it, as it accepts the hand-written form, and prints `1`.
It still rejects a struct on a cycle with no list edge
(`recursiveStruct`), as the compiler does.

## Classification

Compiler bug, ruled by the human on 2026-11-18 (#47).

## Decision and rationale

The decorator is documented to produce the
initializer that is written by hand, which compiles. The error is the
one of D-0006, modular/modular#7398, which probably has the same cause.

## Fixed by the nightly

Mojo 1.2.0 also rejected the decorated forms with
`A` declared first, `cycle_fieldwise_init` with "invalid implicit move:
unexpected keyword argument 'move'": the synthesized initializer of `B`
called `A.__init__(move=...)`, not synthesized yet inside the cycle,
which resolved against `A`'s own `__init__`; and `cycle_fieldwise_init_both`,
with both structs decorated, with "invalid call to '__init__': no
candidates found". The nightly 1.3.0.dev2026111905 compiles both, and
each prints `1`, as the model does; `known.json` no longer lists them.

## Resolved at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 compiles the reproducer and prints `1`,
as the model does, and `known.json` no longer lists it (#1392, #1394).
Its rule for cycles is in
[conformance-classes-structs.md](../decisions/conformance-classes-structs.md#cycles-of-structs).

## Upstream report

None needed, since the nightly 1.4.0.dev2026121305 fixes it. The draft
stays in [its record](compiler-bugs/d0004.json), unfiled.
