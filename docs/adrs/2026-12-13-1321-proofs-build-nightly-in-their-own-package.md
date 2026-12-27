# Proofs build nightly in their own package, outside the PR gate

Status: accepted
Tier: direction; area: lean-model

## Decision

- The proofs about the model live in `proofs/`, a Lake package of their own
  that requires the model from `../lean`: the soundness proofs, the proofs
  about the check of the explicit form, the lemmas they rest on, and their
  tests. Their modules are `MojoGrimoireProofs.*` and
  `MojoGrimoireProofsTest.*`; their declarations keep their namespaces.
- `lean/` holds the model, its tests, the generators and the suite runner.
  No module of `lean/` imports `proofs/`.
- Pull requests and the merge queue build `lean/` and the spec only. The
  nightly workflow `proofs.yml` runs the hook `proofs`,
  `scripts/build-proofs.sh`: the proofs, their tests, the axiom check of
  the proofs and the model, and `leanchecker --fresh`. Its failure is a
  report, and blocks nothing.
- `proofs/` holds only the declarations that hold against the model on
  `main`. The others are in `proofs-broken/`, under the same paths, and no
  build reads them. So a failure of the nightly run means that a change to
  the model broke one more proof.
- A model change never edits `proofs/` to keep it building. A PR of its own
  repairs a proof that broke, or moves it to `proofs-broken/` with what
  rests on it.
- The same nightly run checks that the soundness statements still read as
  the human approved them. No pull request runs a pinned-statement check
  (ADR-2026-12-05-0915).
- The spec documents the model alone. The proofs' sections of the spec are
  on `main` at e9b67a3, for when the proofs come back.

The human ruled this on 2026-12-13 (ADR-2026-12-13-1320). On 2026-12-23
they ruled that the proofs resume beside the features, the easiest first,
and on 2026-12-27, once the main soundness theorems held again, that the
nightly run checks their statements.

## Why

A checker fix had to keep every proof that unfolds the checker building,
so proofs set the pace of model work. A separate package keeps the
existing axiom check intact: `#check_axioms` in `lean/` still fails on a
file of `lean/` that it does not import, and the proofs' own check covers
`proofs/` the same way.

From 2026-12-14 the nightly run failed every night, and stopped at the
first 14 broken files of 276, so it no longer showed when a proof broke.

## Rejected alternatives

Keeping the files in `lean/` and leaving them out of the default targets
was rejected: the axiom check requires every file of `lean/` to be
imported, and the spec renders every module of `lean/MojoGrimoire`.
Moving only `Soundness/` was rejected: 131 proof modules under `Check/`
would still tax every checker change. A nightly check that accepts a
recorded list of failures was rejected: it needs a checker of its own,
where the ordinary build does the same with the broken proofs moved out.
