# Current decisions: spec

This page says what holds today for the specification document and its
published site. It is the record: when this page and an ADR disagree, the
page wins (ADR-2026-11-15-1902). The site's library and its checks are a port
of the one in the human's project funk, adapted to this repository.

## What the spec is

The spec is the Lean of `lean/MojoGrimoire` rendered with Verso, in the style
of the WebAssembly specification (ADR-2026-11-15-2030). The Lean definitions
are normative; the prose makes them readable. Each declaration is shown as a
readable block, prose with KaTeX math and grammar boxes, with its Lean one
click away under the block in an HTML `<details>`. The human asked for funk's
approach on 2026-11-15.

`docs/spec/` is a Lake package, `mojospec`, that requires `lean/` by path and
Verso at the tag of the Lean toolchain. It holds the document
`MojoSpec.lean`, the readable documents of each module in `MojoSpec/`, and
the library `MojoSpecSite/` that checks them. It adds no definition that the
semantics depends on. The rendered document is a build output and is not
committed.

Rejected: readable prose in `lean/`'s doc comments only. `lean/` has no Verso
dependency, so its doc comments cannot hold the checked directives.

## The spec documents the language

The spec is a specification of Mojo, the subset that the model defines, not
documentation of the software that implements it. The human ruled this on
2026-12-03. Its chapters follow the life of a program, in the manner of the
WebAssembly specification:

0. The reference version: the version of Mojo that the spec describes.
1. Structure: lexical structure, abstract syntax and concrete syntax, and
   what the subset leaves out.
2. What a program leaves implicit: `Self`, operators on structs, and the
   types that inference fills in.
3. Validation: which programs are valid, and which error an invalid one
   reports.
4. Destruction of values: where a valid program destroys each value.
5. Execution: what a valid program does when it runs.
6. Soundness: what validation guarantees about execution, in a chapter
   for the statement, the fragments and their theorems, then one for
   each area of the proofs.
7. Appendix A, "Gaps and divergences": each known gap, a part
   of Mojo that the model does not cover yet, and each known divergence, a
   part that it covers but where it differs from the compiler today, with
   an example.

The introduction names the reference version, the version of the Mojo
compiler that served as the oracle of the specification, and the first
chapter defines it. A move of the Mojo pin updates both.

The spec's own prose, in `MojoSpec.lean` and in the readable documents,
follows these rules:

- It states each rule as the language's: "a program is rejected with…",
  "evaluating e…", not "the checker rejects…" or "as the compiler does".
- It names the Mojo compiler only in the introduction, the chapter on the
  reference version and Appendix A. It does not name the
  software of the model, such as the parser, the checker, the elaborator,
  the interpreter, the driver or the conformance suite.
- It cites no issue and no ADR, but in Appendix A, whose entries link the
  issues that track them. That history stays in git, in the ADRs and in
  the Lean.

The spec does not render what documents the software: the modules that
only implement the model, the `/-! -/` docs of the Lean modules, and the
ADRs. Those stay in `lean/` and `docs/adrs/`. The hidden Lean under each
block is the Lean itself, doc comments included, and is not held to these
rules.

The build checks these rules with a plain search, which the human asked
for on 2026-12-03, to be refined if it gets in the way
(`MojoSpecSite/Prose.lean`). In the prose of `MojoSpec.lean` and of each
readable document, outside code, directives and metadata, it fails on a
word that names the software or the compiler (`softwareWords`), on an
issue number such as `#12` and on an ADR citation. It skips the three
places that may name the compiler: the introduction before the first
chapter, the chapter on the reference version, and Appendix A with the
chapters it includes.

## Appendix A

Appendix A, "Gaps and divergences", lists every known place where the
spec and the compiler at the reference version part ways, each with an
example program. The human asked on 2026-12-03 for all of them:

- **Known gaps** (`MojoSpec/Chapters/Gaps.lean`): parts of Mojo that the
  spec does not define yet, whether it marks them as outside the subset or
  rejects them.
- **Divergences where the compiler has a bug**
  (`MojoSpec/Chapters/CompilerBugs.lean`): one entry per entry of the
  [decision log](../conformance/decision-log.md) that is neither a pin nor
  resolved or withdrawn, saying what the fixed compiler does.
- **Divergences where the spec is wrong**: every open conformance gap,
  under the epics #163 and #445, that changes which programs are valid
  (`Validity.lean`), which error a program reports (`Errors.lean`) or what
  a program does (`Behaviour.lean`).

Each entry links its issue or names its decision-log entry. The appendix
leaves out the open issues that change no program's meaning: the cost of
checking and running, and the conformance runner's own patterns.

The appendix follows the work in the same PR. A PR that fixes a gap or a
divergence removes or narrows its entry; a PR that files a conformance
gap, or adds a decision-log entry, adds one, with a
[companion program](conformance-pin.md#the-examples-of-appendix-a) when its
example leaves out a declaration, and with the
[recorded result](conformance-pin.md#the-examples-of-appendix-a) of its
example, which CI compares with the model. An entry may hold several
issues of one shape; it goes when the last of them closes.

Each entry is a Markdown file of its own, in the directory named as its
chapter, such as `MojoSpec/Chapters/Errors/`, and the chapter ends in
`{appendixEntries}`, which renders them (`MojoSpecSite/Appendix.lean`). A
file has one `# ` heading, the entry's title. An entry that groups others,
such as the two halves of `Validity.lean`, is a file `X.md` with its
entries, under one `## ` heading each, in the directory `X/` beside it. A
file is named by the first issue it links, or by its decision-log entry,
then by its title, such as `126-names-that-are-not-declared.md` or
`d-0002-….md`; the chapter shows its entries in that order, a leading
number by its value. So a PR adds or deletes its own file, and PRs that
fix different gaps never conflict, as they did while each chapter was one
list (2026-12-09: the human chose this to cut merge conflicts). Plain
Markdown is enough: an entry needs headings, paragraphs, lists, code
blocks, code spans and links.

Rejected: rendering the software's documentation in a second document on
the same site, or in an appendix of the spec. The human chose on 2026-12-03
to leave it to the Lean doc comments and `docs/adrs/`.

## Every module, from the first

No Lean module of the model merges without its spec section, formal and
readable. The human ruled this on 2026-11-15: as soon as there is Lean code,
it has its documentation.

Every module of the language, that is, each module of `lean/MojoGrimoire`
but those that only implement the model, has its section. The readable
blocks of the module `MojoGrimoire.X.Y` are the Verso document
`docs/spec/MojoSpec/X/Y.lean`, the module `MojoSpec.X.Y`. The chapter of
its area, such as `MojoSpec/Validation.lean`, imports it and renders the
section with
`{includeReadable "." MojoGrimoire.X.Y "Title" MojoSpec.X.Y (level := 1)}`,
in the order that the chapter is read. `MojoSpec.lean` includes only the
chapters, so a PR that adds a section edits only the chapter of its area,
and the root document stops growing. The human ruled on 2026-12-04 that
each area has its own chapter with a hand-ordered list (#525). Rejected:
lists generated from the module names, which would order the reading by
file name.
A module that declares nothing renders with `{includeLiterate}` and has no
document.

Rejected: writing the document once the model exists, which would leave a
backlog documented in a hurry.

Soundness is split by area into sibling chapters, so that no chapter
outgrows the file-size budget and the sections of one area go to one file.
`MojoSpec/Soundness.lean` holds the statement, the fragments and the
soundness theorem of each. `SoundnessScalar.lean`, `SoundnessLists.lean`,
`SoundnessStructs.lean`, `SoundnessDestruction.lean` and
`SoundnessReferences.lean` hold the rest: the `*Elab` modules and those
that destroy values go to destruction; the `List*`, `Struct*` and `Ref*`
modules to their area; and the `Scalar*` modules, with those on execution,
the store and validation in general, to scalar code and calls.
`MojoSpec.lean` includes each with `{include 1 …}`, as it includes
`ValidationCases.lean`, because the check that every module has a section
reads only the chapters that `MojoSpec.lean` includes.

## Checks that keep the prose true to the Lean

Drift between a readable block and its Lean is a build error
(ADR-2026-11-15-2030). `MojoSpecSite` checks, when the document is
elaborated:

- `:::readable N₁ … Nₖ` names the declarations a block explains, of one
  module, and each must exist.
- Each declaration a block names is pinned to a fingerprint of what it
  says, on its own line of the `pins` code block that ends the document,
  with a blank line between two lines (ADR-2026-12-09-1922): a theorem's
  statement, a definition's type and source text, an inductive type's
  constructors, a structure's fields. A new proof of a theorem keeps it,
  and so do comments and blank lines. A definition counts as its author
  wrote it, not as Lean compiles it: a type that it uses counts by its
  name, so a constructor that a `_` arm covers, or a field that
  `{ s with … }` leaves alone, changes the type's own pin and no other. The
  human chose this on 2026-12-23. Rejected: hashing the compiled term,
  which spells those out, so that half of the changed pins belonged to
  definitions that nobody had edited, and PRs clashed on them.
- A definition that the prose restates, from any module, is added with
  `(pin := P)`, and pinned on its own line too. Pins stay explicit, and the
  pins block holds no line that no block names or pins.
- A `grammar T` box shows every constructor of `T` exactly once.
- `{includeReadable}` fails unless the document explains every declaration
  of the module exactly once, and fails on a document with no block.

When the Lean changes, the build fails and prints the new signatures and
the lines of the pins block to set. Read the block again against the Lean,
correct it, then set those lines in the same PR. Two PRs that change
different declarations change different lines, so they merge without a
conflict; a conflict in a pins block means both changed one declaration. A
stale fingerprint forces a look, not a correct rewrite; that stays with
review.

### Module docs and every module

A module's `/-! -/` docs document the implementation, and the spec does not
render them; the prose that opens a section is in its readable document,
before its first block. Each readable document still holds one
`:::moduleDocs` directive, closed by `:::` on the next line, exactly when
its module has `/-! -/` docs: it says they were read. The pins of the
module's declarations keep them read. When a declaration changes, read its
block, the module's docs where they speak of it and the section's opening
prose again, then set its line.

Every module of the language under `lean/MojoGrimoire` is in the spec.
`mojospec` fails when `docs/spec/MojoSpec.lean`, or a chapter it includes
with `{include 1 MojoSpec.Chapters.Name}`, has no `{includeReadable}` or
`{includeLiterate}` line for a module. The modules that only implement the
model are listed in `MojoSpecSite.implementationModules`: the parser's monad
(`MojoGrimoire.Parse.Monad`), the storage of a list's elements, and every
module of the command-line driver (`MojoGrimoire.Driver`) and of the printer
(`MojoGrimoire.Print`, ruled on 2026-12-03 in #493), whose entries stand for
all the modules below them. `mojospec` fails when a listed module has a
section, or does not exist. A module goes on the list only when none of its
declarations defines part of the language; a module that mixes the two is
split first, as `MojoGrimoire.Parse.Monad` was split from
`MojoGrimoire.Parse.Parser`. A chapter that would push `MojoSpec.lean` over
the file-size budget moves to `MojoSpec/Chapters/`.

## Building the spec

`scripts/build-spec.sh [OUTPUT_DIR]` builds `docs/spec/` and renders the site
to `OUTPUT_DIR/html-multi`, by default under `docs/spec/_out`. It applies the
guards of `scripts/build-lean.sh` (ADR-2026-11-15-1905) to both packages.
`--update` runs `lake update` in `docs/spec/` under the same guards; never
run a bare `lake update` there. `docs/spec/lean-toolchain` is a link to
`lean/lean-toolchain`, so the two packages always share one toolchain, and a
toolchain bump moves Verso's `rev` to the matching tag in the same PR.

Before it builds any module of `MojoSpec`, Lake writes the literate JSON of
every module of the model, in parallel (`needs` in `docs/spec/lakefile.toml`),
and `{includeReadable}` reads the file. Until 2026-12-31 it called Verso's
`loadModuleJson`, as `{includeLiterate}` still does, which starts Lake again
for each module, one after the other within a chapter: CI then took 28 minutes
for the spec, and 14 without it, for the same pages. The price is that a build
of one document alone waits for the JSON of the whole model too, about six
minutes from scratch on CI.

`docs/spec/` builds without `--wfail`: Verso's warnings are not ours. Our
code in `lean/` still fails on any warning through `lean-build`.

The manual `spec` hook runs the script. CI runs it in the job `Spec`, in the
merge queue only ([process-ci.md](process-ci.md#pull-requests-and-the-queue)),
and `spec.yml` runs the script when an agent asks for it
([the spec on request](process-ci.md#the-spec-on-request)). CI caches
`docs/spec/.lake/packages` with the toolchain, keyed by
`lean/lean-toolchain` and `docs/spec/lake-manifest.json`; Verso's build
lives there, and `pages.yml` saves it for `main`.

## Publishing the site

Every push to `main` deploys the document to GitHub Pages through
`.github/workflows/pages.yml`, which also runs by hand. Pull requests never
deploy. The `build` job, which may only read the repository, runs
`scripts/build-spec.sh`, writes the explorer into `html-multi/explorer`
([conformance-explorer.md](conformance-explorer.md#the-published-explorer))
and uploads `html-multi`; the `deploy` job, the only
one with `pages: write` and `id-token: write`, runs no code from the
repository. The deploy tries up to three times, each only if the one before
failed. It restores the elan installer that `ci.yml` saves, and saves the
Lean toolchain and Verso's build for `main`, since CI on `main` does not
render the spec.

A newer push to `main` waits for a run in progress, and replaces any push
that waited before it, so the site is at most two runs behind `main`. Until
2026-12-23 it cancelled the build in progress. Replayed over the last 144
pushes with a run of 20 minutes, that left the site up to 96 minutes behind,
and waiting leaves it at most 40.

Rejected: building the site nightly. It would leave the site up to a day
behind `main` and catch no breakage that the merge queue's `spec` hook does
not, and the Pages build holds up neither pull requests nor the queue.

Pages must be enabled with the source "GitHub Actions" in the repository's
settings; the human does this once. The repository's default branch is
`main`, and the `github-pages` environment allows deployments from `main`
only. Enabling Pages writes the default branch of that moment into the
environment's branch rule. On 2026-11-16 that branch was not `main`, and
every deploy from `main` was rejected until the rule was changed.

Rejected: committing the HTML to a `gh-pages` branch, which puts build
output in git and needs `contents: write` in the job that runs Lake.

### Every page names its commit

`scripts/build-spec.sh` passes the first 12 hex digits of `HEAD`, with
`-dirty` when `git status --porcelain` lists anything, in `MOJOSPEC_COMMIT`,
and in Actions the commit's page in `MOJOSPEC_COMMIT_URL`.
`docs/spec/MojoSpecMain.lean` reads both when it renders and adds "Built
from commit …" to every page. Reading them at render time, not while the
document elaborates, keeps a warm local build from showing a stale commit.
