# A change is verified by a judge that the change cannot edit, and its PR names that judge

Status: accepted
Tier: direction; area: process

## Decision

- The model has three judges: the Lean kernel, for what is proved, with the
  build's checks of ADR-2026-11-15-1906; the pinned compiler, through its
  recorded results in `tests/` (ADR-2026-11-15-1907); and the tests and
  `#guard`s.
- A PR that changes the code of the model, in `lean/MojoGrimoire/`, edits
  neither a recorded result, nor who may disagree with one, nor what counts
  as agreement. It may make the judge stricter: add a program with its
  result, take one off a list of excuses, or give a class to a rejection
  that had none.
- A PR that records results again on purpose, such as a move of the pin,
  changes no model code.
- `main`'s copy of the check judges each PR (#288).
- Every PR names its judges under `Verified by` (#289).

## Why

The compiler is the reference, but in a diff it is only JSON. A PR that
changes the model together with the results it is compared with can turn a
regression into agreement, and only a careful review would notice. When the
two are apart, no agreement is one that the change arranged. Naming the judge
tells a reviewer, and the next agent, how much a passing PR shows. The human
approved this on 2026-11-24 (#287).

## Rejected alternatives

- CODEOWNERS on the recorded results: the project has one maintainer, and
  agents open PRs under that account, so a required owner review adds no
  second judge.
- Review alone, through the high-stakes paths of `REVIEW.md`: a review is
  the step most likely to miss one changed line among thousands of results.
- Counting `sorry` and enforcing the count at gates: the build already fails
  on it, which is stricter.
