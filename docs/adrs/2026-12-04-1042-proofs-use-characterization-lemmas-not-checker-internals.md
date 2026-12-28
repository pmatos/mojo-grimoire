# Proofs use characterization lemmas, not the checker's internals

Status: accepted
Tier: direction; area: lean-model

## Decision

- A proof reaches a function of the checker, such as `checkSimple`,
  `checkExpr` or `placeTy`, only through lemmas that state what the function
  does, one case or one kind of input at a time. These lemmas are stated
  next to the function, in its module or in a sibling module of `Check/`,
  such as `MojoGrimoire/Check/PlaceCases.lean` for `placeTy`.
- Only those lemmas unfold the function. A proof elsewhere does not
  `unfold`, `simp`, `rw` or `dsimp` with the function's definition.
- No Lean source names a matcher that Lean generates, such as
  `checkSimple.match_5`. The pre-commit hook `no-generated-matchers` rejects
  `.match_` followed by digits in `lean/` and `proofs/`, except in the test
  `AxiomsBans`, which is about such a name.
- The rule binds every new proof, and every proof that a PR rewrites. A
  proof through which a PR only passes an argument or a premise may wait.
  Older proofs move to lemmas over time, starting with `checkSimple`,
  `checkExpr` and `placeTy`.

The human ruled this on 2026-12-04, and on 2026-12-07 which changed proofs
it binds (#527). The ruling on the hook named `lean/`, where the proofs then
were. On 2026-12-28 the human extended the hook to `proofs/`.

## Why

#476 moved the start of `checkSimple`'s declaration case into a new
function, `checkDeclInput`, without changing what the checker does. It
still broke two proofs that #488 had just landed. One rewrote a step that
had moved. The other named the generated matcher `checkSimple.match_13`,
which became `match_5`, and finding the new name took a dump of the
environment. A proof that unfolds a function depends on how it is written.
When proofs depend on lemmas instead, a change that keeps what the function
does proves those lemmas again, in the same PR and next to the function,
and no proof elsewhere breaks.

## Rejected alternatives

- **A convention on the page alone.** It does not stop new proofs from
  unfolding the checker, so the number of proofs that a refactor breaks
  keeps growing.
- **Fixing the four `match_N` references without the hook.** The pattern
  would come back with the next proof that needs a matcher.
- **Moving every proof at once.** One large PR, which no single review
  could settle; proofs move when they are touched.
