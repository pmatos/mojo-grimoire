# The Lean model is pinned to a stable Lean release, depends only on Plausible, and is built by one script

Status: accepted
Tier: direction; area: lean-model

## Decision

- **One pin.** `lean/lean-toolchain` names a stable Lean release, today
  `v4.36.0`. No nightlies and no release candidates. A toolchain bump is one
  PR, which fixes every warning the new release raises.
- **`lean/` is one Lake package, `mojo-grimoire`, with one dependency:**
  Plausible, Lean's QuickCheck, at the tag of the pinned Lean release, for
  the generators of programs and the property tests. The human ruled it in
  on 2026-11-26 (#294). No Mathlib, no Lean-MLIR. Adding another means
  editing this ADR first, with the human's ruling. The model itself,
  `MojoGrimoire`, imports no dependency, so that the spec, which imports
  it, renders none. The spec document in `docs/spec/` is a separate
  package that requires Verso (ADR-2026-11-15-2030); `lean/` never does.
- **Its libraries and executable.** `MojoGrimoire` is the model,
  `MojoGrimoireTest` its tests, and `MojoGrimoireCheck` runs the axiom
  check (ADR-2026-11-15-1906). `MojoGrimoire`, `MojoGrimoireTest` and
  `MojoGrimoireGen` build every module under their directories. The executable `mojo-grimoire` has the root module
  `MojoGrimoireCli`, which is also declared as a library, so that the axiom
  check can import it and Lake builds it first. The human approved that library on 2026-11-18
  (#100). `MojoGrimoireSuite` reads the programs of `tests/`, and
  `MojoGrimoireGen` holds the generators of programs (#493);
  `docs/decisions/lean-model.md` lists them all.
- **One build command.** Every Lake run in `lean/`, in hooks, CI or by hand,
  goes through `scripts/build-lean.sh` or applies its guards: it unsets each
  variable that `git rev-parse --local-env-vars` lists, sets
  `GIT_CEILING_DIRECTORIES` to `lean/.lake/packages`, and unsets `GH_TOKEN`
  and `GITHUB_TOKEN`.

The human chose Lean 4.35.0 on 2026-11-15, and ruled the update to 4.36.0
on 2026-11-27 (#343).

## Why

One pin makes the build reproducible. The roadmap's first phases need only
core Lean. In funk, Lake's git calls inside a package clone rewrote the
repository's `origin` when run from a hook, which the guards prevent.
Lakefiles and elaboration can run arbitrary code, so the build holds no
tokens. Plausible is the base that the human chose for generators and
shrinking over a hand-written one; pinning it to the toolchain's tag keeps
one pin for both.

## Rejected alternatives

- **No dependency, with a small generator and shrinker in the tests.**
  The recommendation that the human ruled against on 2026-11-26 (#294).
- **Depend on Mathlib now.** Nothing needs it yet, and it adds thousands of
  modules and a cache to keep working. It can come later at the same pin.
- **`leanprover/lean-action` in CI.** A checksummed elan tarball needs no
  third-party action.
