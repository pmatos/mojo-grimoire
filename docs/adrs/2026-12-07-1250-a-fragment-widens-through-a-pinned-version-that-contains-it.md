# A fragment widens through a pinned version that contains it

Status: accepted
Tier: direction; area: lean-model

## Decision

- A pinned soundness fragment `F` keeps its name, and so does its
  theorem. It widens in three steps, each a PR:
  1. A Lean PR defines the wider fragment as `F.vN`, the `N`th widening
     of `F`, with every definition it changes under a new name. It proves
     `F.vN.contains : ∀ prog, F prog → F.vN prog` against `F` as approved,
     registers `F.vN` with the conformance counter, and tests the
     examples that step 2 shows. It pins `F.vN`, its new definitions and
     `F.vN.contains`, as new pins.
  2. A PR that changes only the manifest adds `F`'s new statement,
     `F := F.vN`. The human approves and queues it.
  3. A Lean PR makes `F` that alias, proves `F`'s theorem for it, and
     drops the old statement.
- A widening never changes another pinned definition: what `F` rested on
  stays as the human approved it.
- The body of step 2 follows `.github/PULL_REQUEST_TEMPLATE/pinned-statements.md`:
  one plain sentence on what `F` now covers, two or three Mojo programs
  that `F.vN` newly covers and one it still excludes, the theorem
  `F.vN.contains`, and the number of conformance programs that `F` and
  `F.vN` cover. The `pinned-pr-body` check fails a body without them.
- One widening per feature that the human would name, such as "structs
  with list fields", not one per proof step.

The human ruled the two-step approval and the body's form on 2026-12-07
(#612).

Paused since 2026-12-13, with the proofs (ADR-2026-12-13-1321): no
fragment widens until the proofs come back.

## Why

The human judges what a fragment covers from examples and counts, not
from Lean. A PR that changes only the manifest cannot hold a proof, and
once `F` changes the old `F` is gone, so the proof that nothing covered
drops out comes first, against the `F` the human approved. Pinning
`F.vN` before step 2 freezes what the human sees.

## Rejected alternatives

- **A new fragment name per step** (option (b) on #612). Each new
  fragment would be pinned without the human seeing it, and moving the
  headline theorem to it is a statement change anyway.
- **Proving `old ⊆ new` after the switch** against a copy of the old
  definitions. Showing that the copy is faithful needs a check of its
  own.
