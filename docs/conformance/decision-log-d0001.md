# D-0001 in detail: Mojo 1.2.0 as the reference

This page holds the decision of
[D-0001](decision-log.md#d-0001-pin-mojo-120-as-the-reference), whose
summary stays in the decision log. It was moved out of the log on
2026-12-10, so that the log stays within the file-size budget (#776).

## Decision and rationale

The reference is the commit of the tag `mojo/v1.2.0`, the newest tag of
the 1.2 release line on 2026-11-15. `scripts/build-mojo.sh`, removed by
D-0007, built the compiler from a checkout at that commit and refused any
other. The Phase 0 baseline at this pin is
[phase0-baseline.md](phase0-baseline.md).
