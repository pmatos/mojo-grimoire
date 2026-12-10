# D-0001 in detail: Mojo 1.2.0 as the reference

This page holds the decision of
[D-0001](decision-log.md#d-0001-pin-mojo-120-as-the-reference), whose
summary stays in the decision log. It was moved out of the log on
2026-12-10, so that the log stays within the file-size budget (#776).

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-15
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868)
- Program: n/a
- Compiler: n/a
- Model: n/a
- Classification: n/a, a pin is not a disagreement
- Decision and rationale: the reference is the commit of the tag
  `mojo/v1.2.0` ([detail](#decision-and-rationale)).

## Decision and rationale

The reference is the commit of the tag `mojo/v1.2.0`, the newest tag of
the 1.2 release line on 2026-11-15. `scripts/build-mojo.sh`, removed by
D-0007, built the compiler from a checkout at that commit and refused any
other. The Phase 0 baseline at this pin is
[phase0-baseline.md](phase0-baseline.md).
