# D-0025 in detail: the nightly 1.4.0.dev2026121305 as the reference

This page holds the detail of
[D-0025](decision-log.md#d-0025-move-the-pin-to-the-nightly-140dev2026121305),
whose summary stays in the decision log.

## Summary

- Date: 2026-12-14
- Mojo release and commit: 1.4.0.dev2026121305
  ([detail](#mojo-release-and-commit))
- Program: n/a
- Compiler: n/a
- Model: n/a
- Classification: n/a, a pin is not a disagreement
- Decision and rationale: the human ruled on 2026-12-14 that the
  reference moves from the nightly 1.3.0.dev2026111905 (D-0007) to the
  nightly `mojo==1.4.0.dev2026121305`, stays on that version until the
  move is done, and lands as one PR to `main` (#1392, #1393). What
  changed is [below](#what-changed).

## Mojo release and commit

1.4.0.dev2026121305, which reports `Mojo 1.4.0.dev2026121305 (bc7fccf2)`.
Its own commit is not public. Its source is read at the nearest public
commit of `modular/modular`, `83397341b85f8cdef2a9770f47b7a42aeb239a2b`,
"[Release] Pin lockfiles to Mojo 1.4.0.dev2026121205, MAX
27.1.0.dev2026121205", one nightly earlier.

## The wheels

`scripts/install-mojo.sh` refuses the install unless the wheels of the
driver, `mojo` (`c73fb0c5…`), the compiler, `mojo_compiler`
(`17c617a1…`), and the standard library, `mojo_compiler_mojo_libs`
(`4f64092c…`), have their pinned sha256. The human approved the hashes on
2026-12-14 (#1393).

## What changed

The suite was recorded again from the new nightly, and the model follows
it:

- Structs that form a cycle through a list are accepted (#1394).
- A subscript of an array, or a `ref` or `mut` list parameter passed on as
  a `ref`, no longer invalidates references into list elements (#1395).
- A call whose result is built in a place that one of its arguments reads
  is rejected as aliasing (#1396).
- A nested literal in a list literal is built in the order of the text
  (#1397).
- A function value that is copied converts to a function type with other
  parameter names (#1398).
- Some diagnostics have new texts, and some members new names (#1399).

Departures that end with the move:

- The nightly fixes D-0004, D-0006, D-0010, D-0013, D-0017 and D-0021. It
  does what the model already did.
- D-0002 and D-0019 are retired. The nightly rejects their programs, and
  the human ruled that these rejections are the language, as they are for
  #685 (#1393).

D-0003, D-0008, D-0009, D-0011, D-0012, D-0014, D-0015, D-0016, D-0018,
D-0020, D-0022, D-0023 and D-0024 reproduce unchanged.
