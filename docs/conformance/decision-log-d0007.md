# D-0007 in detail: the nightly 1.3.0.dev2026111905 as the reference

This page holds the detail of
[D-0007](decision-log.md#d-0007-pin-the-nightly-130dev2026111905-as-the-reference),
whose summary stays in the decision log. It was moved out of the log on
2026-12-02, so that the log stays within the file-size budget (#423).

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-19
- Mojo release and commit: 1.3.0.dev2026111905
  ([detail](#mojo-release-and-commit))
- Program: n/a
- Compiler: n/a
- Model: n/a
- Classification: n/a, a pin is not a disagreement
- Decision and rationale: the human ruled on 2026-11-19 that the reference
  is the latest nightly, pinned as the wheel `mojo==1.3.0.dev2026111905`
  from Modular's nightly index and checked by sha256 (#160). Every suite
  program was recorded again from it; what changed, and how the wheels
  are checked, is [below](#the-wheels).

## Mojo release and commit

1.3.0.dev2026111905, which reports `Mojo 1.3.0.dev2026111905 (a549e6a6)`;
its own commit is not public, and its source is read at
`10c54f6f5bf5725e3da0d189a67735594696a262` of `modular/modular`,
"[Release] Pin lockfiles to Mojo 1.3.0.dev2026111905". The summary's
line moved here on 2026-12-10, so that the log stays within the
file-size budget (#776).

## The wheels

`scripts/install-mojo.sh` replaces `scripts/build-mojo.sh`: it installs
the wheel outside the repository and refuses it unless the wheels of the
driver, `mojo` (`8fe3eaa6…`), the compiler, `mojo_compiler`
(`55270afc…`), and the standard library, `mojo_compiler_mojo_libs`
(`80df184f…`), have their pinned sha256.

## What changed

Every suite program was recorded again from the nightly. Against the
results of 1.2.0, only five changed outcome, all departures that the
nightly fixes: D-0005's three programs, which it now rejects, and two of
D-0004's, which it now compiles. One program changed against the model,
`basics/int_literal_left_comparison`, until then in `rejected/`: the
nightly reads a literal `[e]` on the left of a comparison with an `Int`
as an `Int`, and the model follows it. D-0002, D-0003 and D-0006
reproduce unchanged.
