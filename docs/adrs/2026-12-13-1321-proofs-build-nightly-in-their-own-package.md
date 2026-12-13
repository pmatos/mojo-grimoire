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
- A model change never edits `proofs/` to keep it building. Repairing the
  proofs is work of its own, which the human schedules.
- No CI job runs the pinned-statement check while the proofs are parked
  (ADR-2026-12-05-0915). The manifests in `docs/pinned-statements/` stay as
  they are.
- The spec documents the model alone. The proofs' sections of the spec are
  on `main` at e9b67a3, for when the proofs come back.

The human ruled this on 2026-12-13 (ADR-2026-12-13-1320).

## Why

A checker fix had to keep every proof that unfolds the checker building,
so proofs set the pace of model work. A separate package keeps the
existing axiom check intact: `#check_axioms` in `lean/` still fails on a
file of `lean/` that it does not import, and the proofs' own check covers
`proofs/` the same way.

## Rejected alternatives

Keeping the files in `lean/` and leaving them out of the default targets
was rejected: the axiom check requires every file of `lean/` to be
imported, and the spec renders every module of `lean/MojoGrimoire`.
Moving only `Soundness/` was rejected: 131 proof modules under `Check/`
would still tax every checker change.
