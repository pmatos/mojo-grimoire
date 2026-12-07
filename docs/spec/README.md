# The Mojo specification

mojo-grimoire's specification of Mojo is literate Lean, rendered with Verso
(ADR-2026-11-15-2030). It documents the language, not the software that
implements it: its prose names the Mojo compiler only where it names the
reference version and in Appendix A, "Gaps and divergences", and never the
parser, the checker or the interpreter
([the rules of its prose](../decisions/spec.md#the-spec-documents-the-language)).
The build fails when the prose of a section names the software or the
compiler, or cites an issue or an ADR (`MojoSpecSite/Prose.lean`).

Its formal content is the Lean modules of the package `mojo-grimoire` in
[`lean/`](../../lean); this directory is the Verso
document that renders them, with prose in the style of the WebAssembly
specification. [`MojoSpec.lean`](MojoSpec.lean) gives the order of the
chapters and the prose that belongs to no definition. Once GitHub Pages is
enabled, every push to `main` publishes it
([publishing the site](../decisions/spec.md#publishing-the-site)).

## Readable blocks

Each section shows a readable block in place of each declaration, and hides
the Lean under it in a `<details>`. The blocks of the module
`MojoGrimoire.X.Y` are the Verso document `MojoSpec/X/Y.lean`. The chapter
of its area, such as [`MojoSpec/Validation.lean`](MojoSpec/Validation.lean),
imports it and renders the section with
`{includeReadable "." MojoGrimoire.X.Y "Title" MojoSpec.X.Y (level := 1)}`.
The chapter on validation imports its documents from
[`MojoSpec/ValidationSections.lean`](MojoSpec/ValidationSections.lean),
which keeps the chapter within the file-size budget, so a section there
adds an import to that file and its line to the chapter.
`MojoSpec.lean` includes only the chapters.
[`MojoSpec/Reference.lean`](MojoSpec/Reference.lean) is the first example.

A block names the declarations it explains, pins with `(pin := …)` each
further definition its prose restates, and pins their fingerprint:

```
:::readable MojoGrimoire.referenceMojo (pin := MojoGrimoire.MojoVersion) (fingerprint := "…")
*Definition: the reference version.* ...
:::
```

The build fails when a declaration's statement, body, fields or
constructors change, printing the new signatures and fingerprint. A body
includes the helpers that Lean generates for it, such as the body of a
recursive definition and its pattern matchers: read the
block again against the Lean, correct it, then pin the new fingerprint. It
also fails when a declaration of the module has no block, when a
```` ```grammar ```` box misses a constructor or shows one twice, when a
module's `:::moduleDocs (fingerprint := "…")` pin is stale, and when a module
under `lean/MojoGrimoire` has no section
([the checks](../decisions/spec.md#checks-that-keep-the-prose-true-to-the-lean)).

To add a module: write its document under `MojoSpec/`, import it in the
chapter of its area and add its `{includeReadable}` line there, in reading
order, build once with `"0"` as
every fingerprint, and pin the values the build prints after reading each
block against the Lean.

## Modules the spec leaves out

A module that only implements the model, such as the parser's monad or the
command-line driver, has no section. It is listed in
`implementationModules` in [`MojoSpecSite/Modules.lean`](MojoSpecSite/Modules.lean),
and its Lean doc comments document it. The Lean modules' `/-! -/` docs are
not rendered either: the prose that opens a section is in its readable
document, before the first block.

## Build

```sh
scripts/build-spec.sh            # writes docs/spec/_out/html-multi/index.html
scripts/build-spec.sh --update   # for a toolchain bump: lake update, then build
```

The first build compiles Verso and takes a while; later builds reuse it.
