<!--
The body of a PR that changes only docs/pinned-statements/, for the human
to approve and queue. The pinned-pr-body check reads the six sections
below by their headings (docs/decisions/lean-model-trust.md#widening-a-fragment).
For a change that covers the same programs, such as a Lean version bump,
start "What it now covers" with "No change in coverage" and leave the
examples and counts out.
-->

### What it now covers

One plain sentence, such as: `StructFunctions` now also covers structs
with fields of list type.

### Newly covered

Two or three small Mojo programs that the new version covers and the
approved fragment does not. Step 1's tests check each.

```mojo
def main():
    pass
```

### Still excluded

One small Mojo program that the new version still leaves out, and why.

```mojo
def main():
    pass
```

### Only grows

`F.vN.contains`, pinned on `main` by #PR: every program that `F` covers,
`F.vN` covers.

### Conformance programs

`F`: 120 → `F.vN`: 145 (`lake env lean ../scripts/fragment_counts.lean`,
from `lean/`, on `main` at COMMIT).

### Why

Part of #ISSUE: the feature this widening covers, and the Lean PR that
follows.

## Verified by

- none: it changes the manifest alone, which the human approves.
