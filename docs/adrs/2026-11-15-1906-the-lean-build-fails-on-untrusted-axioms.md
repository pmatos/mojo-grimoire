# The Lean build fails on sorry, untrusted axioms, unsafe code and any warning

Status: accepted
Tier: direction; area: lean-model

## Decision

- `MojoGrimoireCheck` runs `#check_axioms` last
  (`lean/MojoGrimoireTest/Axioms.lean`). It checks every module of every
  library of `lean/`, and fails, naming each declaration, on one that:
  - depends on an axiom other than `propext`, `Classical.choice` and
    `Quot.sound`, so a proof by native evaluation fails too;
  - is `unsafe` or `partial`, or an `_unsafe_rec` that is not `partial`;
  - has an `implemented_by`, an `extern` or an `init` attribute;
  - uses directly the state token of `ST` or its primitives, or a private
    declaration of Lean or a dependency that does.

  The human ruled the bans on native evaluation, `init`, `_unsafe_rec`
  and the state token on 2026-12-04 (#544). One exception (the human,
  2026-11-27, #343): the `T.ctorIdx` that Lean 4.36 implements by the
  `unsafe` `T.ctorIdx._impl`, only in exactly the generated shape
  (`isGeneratedCtorIdx`).
- The build also fails when a module could escape the check or stop it
  from running (#537): `scripts/build-lean.sh`
  builds with `lake build --wfail` and fails unless Lake's log of the
  check's own module holds its success line. The area page lists each
  rule.
- The lakefile is trusted configuration, which review guards (the human,
  2026-12-04, #537). The area page lists what a change to it can open
  (#548).
- `scripts/build-lean.sh` then runs `leanchecker --fresh` on the check's
  module, which replays every declaration it imports into a fresh kernel,
  so a declaration that the kernel never checked fails the build (the
  human, 2026-12-04, #545).
- Code that needs any of these stays out of `lean/` until this ADR is
  edited to allow it.

The check is funk's, ported as it stands there.

## Why

The model's interpreter runs the definitions that the soundness proofs are
about, so compiled code must not differ from them, and no proof may rest on a
claim nobody checked. An `example` is not a declaration, so the check never
sees one; only `--wfail` catches a `sorry` in it.

Lean needs the `ctorIdx` pair for `noConfusion`; the area page says which
guarantees it narrows, and why each ban of #544 is needed.

## Rejected alternatives

- **A text search for `sorry` and `partial`.** It cannot see axioms used
  through other declarations, nor code that a macro writes.
- **`#print axioms` for each theorem.** A missing line passes in silence.
- **Judging a module by where its `.olean` lies.** A lakefile setting can
  move this package's `.olean` files among a dependency's.
- **A separate executable that loads the built modules.** It is a second
  Lake entry point to guard.
