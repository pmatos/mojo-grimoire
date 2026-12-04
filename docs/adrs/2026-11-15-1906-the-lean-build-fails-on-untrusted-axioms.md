# The Lean build fails on sorry, untrusted axioms, unsafe code and any warning

Status: accepted
Tier: direction; area: lean-model

## Decision

- `MojoGrimoireCheck` runs `#check_axioms` as its last command
  (`lean/MojoGrimoireTest/Axioms.lean`), naming the root of every library
  of `lean/`, the generated `MojoGrimoireCheckImports` included. It checks
  every imported module under those roots or under its own root, and
  fails, naming each declaration, on one that:
  - depends on an axiom other than `propext`, `Classical.choice` and
    `Quot.sound`, so a proof by native evaluation fails too;
  - is `unsafe` or `partial`, or an `_unsafe_rec` that is not `partial`;
  - has an `implemented_by`, an `extern` or an `init` attribute;
  - uses directly the state token of `ST` or its primitives, or a private
    declaration of Lean that does.

  The human ruled the bans on native evaluation, `init`, `_unsafe_rec`
  and the state primitives on 2026-12-04 (#544).

  One exception (the human, 2026-11-27, #343): Lean 4.36 gives every
  inductive type but a one-constructor one a `T.ctorIdx` implemented by the
  `unsafe` `T.ctorIdx._impl`. The check accepts this pair only for two or
  more constructors and in exactly the generated shape
  (`isGeneratedCtorIdx`), whoever wrote it; `MojoGrimoireTest.AxiomsGuard`
  shows that any other pair is rejected.

  It also fails when a `.lean` file of `lean/` outside hidden directories
  is not imported or lies outside the checked roots, when no imported
  module is under a root, and when any text follows it.
- `scripts/build-lean.sh` builds with `lake build --wfail`, so any warning
  fails the build, a `sorry` inside an `example` included.
- Code that needs any of these stays out of `lean/` until this ADR is
  edited to allow it.

The check is funk's, ported as it stands there.

## Why

The model's interpreter runs the definitions that the soundness proofs are
about, so compiled code must not differ from them, and no proof may rest on a
claim nobody checked. An `example` is not a declaration, so the check never
sees one; only `--wfail` catches a `sorry` in it.

Lean needs the pair for `noConfusion`. It narrows three guarantees: "no
declaration is unsafe" and "none is implemented by other code" each get this
exception, and "the compiled code equals the definitions that the proofs are
about" also assumes that Lean's run-time tag equals the constructor's index.

Native evaluation trusts the compiled code to compute what the kernel would.
`@[init]` breaks that: it replaces a definition's value when its module
loads, so `native_decide` proved `flag = true` beside `rfl : flag = false`.

## Rejected alternatives

- **A text search for `sorry` and `partial`.** It cannot see axioms used
  through other declarations, nor code that a macro writes.
- **`#print axioms` for each theorem.** A missing line passes in silence.
- **A separate executable that loads the built modules.** It is a second
  Lake entry point to guard.
- **Native evaluation when the check reruns it and gets `true`.** The rerun
  runs the same compiled code, so it confirms any mismatch; nothing used it.
- **Staying on Lean 4.35.0.** It stops every Lean update;
  `genCtorIdx false` breaks `noConfusion`.
