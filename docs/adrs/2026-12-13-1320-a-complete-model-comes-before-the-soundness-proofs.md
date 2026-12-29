# A complete model comes before the soundness proofs

Status: accepted
Tier: direction; area: process

## Decision

The project's goal is a model of Mojo as the compiler at the reference
version implements it. Conformance against the compiler judges the model;
no theorem has to hold for a change to land. Until the model covers the v1
scope of the roadmap, work goes to the model, in this order of need:

1. the language the model lacks (gate GM below), widest use first;
2. conformance at scale: more programs from the compiler's tests, the
   manual and the generators;
3. proofs.

The proofs are repaired beside this work since 2026-12-23, by the human's
ruling, the easiest first and the harder parts as features arrive. No
feature waits for a proof.

Gate GM, a complete v1 model, comes before gate G2: every construct of the
roadmap's v1 scope runs in the model, or leaves the subset by a ruling,
and the suite agrees with the compiler except where `known.json` says
otherwise. The proofs already written stay in the repository, and those
that hold build nightly, outside the PR gate (ADR-2026-12-13-1321). The human ruled this on 2026-12-13,
and on 2026-12-29 that GM holds (#1329). The divergences left in finished
features (#2501) do not count against it, and adding language the model lacks
stays first (#2502).

## Why

On 2026-12-13, theorems took 42,400 of the 68,000 non-blank lines under
`lean/MojoGrimoire/`, and definitions 16,700; 298 of its 410 modules were imported
by neither the executable nor the suite runner. Since 2026-12-07, 78 of
the 110 commits that fixed or extended the model also had to edit proofs:
about 14,800 lines of proof beside 17,900 of model code. The model still
lacked `for` loops, floats, `try`, `String` values and tuples. A
soundness theorem for the whole language is a moving target while the
language grows, so each new feature added to the proof still owed.

## Rejected alternatives

Keeping the proofs in the build and only stopping new ones was rejected:
every checker change would still have to keep 42,000 lines of proof
building. Removing the proofs from `main` and keeping them only in git
history was rejected: the nightly build keeps them visible and reusable.
