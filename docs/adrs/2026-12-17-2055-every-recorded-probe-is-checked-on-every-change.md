# Every recorded probe is checked on every change

Status: accepted
Tier: direction; area: process

## Decision

The probes of `tests/sweep/` are a test suite of the model, guarded like
the conformance suite. On every PR and in the merge queue, CI runs the
model on every probe with a recorded result (`scripts/sweep.py check`,
the `probes` hook). A probe may disagree with the compiler only while
`tests/sweep/behind.json` lists it with the issue of its feature. A listed
probe that agrees fails the check, so the change that fixes it takes it
off the list. A probe joins the list only in the change that records its
result, as a new probe is recorded, or in a move of the pin
(`scripts/conformance_lists.py`). The weekly run on the newest nightly
builds the probes too, and a move of the pin records them again, as it
already did. The human ruled this on 2026-12-17.

This extends ADR-2026-12-17-0750: a feature's probes are guarded from the
moment they are recorded, not only once the feature settles and its
probes join the suite.

## Why

On 2026-12-17 the sweep held 2,187 recorded probes, and the model agreed
with the compiler on about 2,060 of them. Only an agent's run by hand
compared them, so a change could break a probe that agreed, and the
weekly run could not see a nightly that changed one. The probes are the
record of each rule, and the rule is the spec.

## Rejected alternatives

Running the sweep by hand, as the human ruled on 2026-11-22 for #96,
when the sweep held only the error-order probes of one issue: the check
now builds the model once, with the conformance hook, and takes a few
minutes. A list that any change may extend was rejected, since it would
let a regression through; so was waiting until each feature settles.
