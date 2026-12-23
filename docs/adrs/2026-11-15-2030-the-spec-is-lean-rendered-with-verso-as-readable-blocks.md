# The spec is Lean rendered with Verso, shown as readable blocks checked against the Lean, from the first module on

Status: accepted
Tier: direction; area: spec

## Decision

- The specification of Mojo that this project writes is a Verso document in
  `docs/spec/`, a Lake package that requires `lean/` by path and Verso at the
  tag named like the Lean toolchain. The Lean definitions in `lean/` are
  normative. `docs/spec/` adds no definition that the semantics depends on,
  and the rendered document is not committed.
- The default view follows the style of the WebAssembly specification. In
  place of each Lean declaration it shows a readable block: prose for a
  capable newcomer, with KaTeX math and grammar boxes. The Lean of the
  declarations, statements and proofs included, sits under the block in a
  `<details>`, one click away. Every line of a module's declarations is on
  the page.
- Drift between a block and its Lean fails the build. A block names the
  declarations it explains and pins a fingerprint of what each says, and of each definition its prose restates, one line per declaration in a
  pins block that ends the document (ADR-2026-12-09-1922). A document explains every declaration
  of its module exactly once, and every module of `lean/MojoGrimoire` that
  defines part of the language is in the spec.
- A definition's fingerprint covers its type and its source text without
  comments, and not the term that Lean compiles the text to. A type that
  the definition uses counts by its name, and the block that explains the
  type changes with it. The human chose this on 2026-12-23.
- **The spec documents the language, not the software.** It specifies Mojo
  as the model defines it, in chapters on structure, validation,
  destruction, execution and soundness. It does not render the modules that
  only implement the model, the Lean module docs, or the ADRs. It names the
  Mojo compiler only in its appendix of divergences, which gives each known
  difference with an example. The human ruled this on 2026-12-03.
- **From the first module on.** No Lean module of the model merges without
  its spec section, formal and readable. CI builds the document on every PR,
  and every push to `main` publishes it to GitHub Pages.
- The machinery is funk's spec site, ported: its readable blocks,
  fingerprints, grammar boxes and Pages workflow. Funk's ADR appendix was
  ported too, and removed on 2026-12-03 with the rest of what documents the
  software rather than the language.

The human asked on 2026-11-15 for funk's way of documenting the
specification, prose with boxed Lean code, from the very beginning.

## Why

The spec must be formal, so that proofs can use it, and readable, so that
people can learn Mojo's semantics from it. Written apart, the two drift. One
source built by CI, with a build that fails when the Lean changes under a
block, keeps them together. Starting with the first module avoids a backlog
of undocumented Lean.

## Rejected alternatives

- **A spec that follows the software.** Until 2026-12-03 the spec had one
  part per component of the model: the checker, elaboration, the
  interpreter, the parser and the driver, and its prose explained each rule
  by what the compiler does. It read as documentation of the software. The
  human asked on 2026-12-03 for a specification of the language instead,
  with the compiler confined to an appendix of divergences.
- **Rendering the software's documentation, in a second document or an
  appendix.** The human chose on 2026-12-03 to leave it to the Lean doc
  comments and `docs/adrs/`.

- **Prose in `lean/`'s doc comments only.** `lean/` has no Verso dependency,
  so its doc comments cannot hold the checked directives, and doc comments
  alone read like Lean.
- **Write the document after the model.** A backlog of hundreds of
  declarations would be documented in a hurry, or not at all.
- **Pins that hash a definition's compiled term.** This was the rule until
  2026-12-23. The term of a match with a `_` arm lists every constructor
  that `_` stands for, and that of `{ s with x := 1 }` every other field, so
  a new constructor or field changed pins of definitions that nobody had
  edited. In ten merges of the night before, 67 pins clashed; with the
  source text, 11 do.
- **Pins that hash every reachable definition.** Almost any change to the
  interpreter would force re-pinning; funk rejected it for the same reason.
