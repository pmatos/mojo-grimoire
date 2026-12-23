# Spec pins are one line per declaration, in a pins block that ends each document

Status: accepted
Tier: direction; area: spec

## Decision

Each readable document under `MojoSpec/` ends in a `pins` code block. It
holds one line for each declaration that the document's readable blocks
name or restate with `(pin := P)`: the declaration's full name, a space,
and its fingerprint. Two lines are separated by a blank line, and a line
that starts with `#` is a comment. The build fails on a declaration whose
line is missing or whose fingerprint has changed, and its message lists the
lines to set. It also fails on a line for a declaration that no block
names, and on a document with no pins block.

`:::readable` and `:::moduleDocs` take no fingerprint. `:::moduleDocs`
says only that the module's `/-! -/` docs were read. A changed
declaration means reading its block again, and the module docs where they
speak of it, before its line is set. `MojoSpecSite/Pins.lean` and
`MojoSpecSite/ReadableElab.lean` implement this. ADR-2026-11-15-2030 says
what a fingerprint covers.

## Why

A block used to pin one fingerprint for all its declarations, and a
module's docs pinned one for every declaration of the module. So any two
PRs that changed one module changed the same line, conflicted when they
merged, and needed a rebuild to find the merged value. In the PRs merged
from 2026-12-01 to 2026-12-09, these lines made 4 in 10 of the conflicting
lines, and a third of the merges of `main` that conflicted had no other
conflict. With one line per declaration, separated by blank lines, git
merges two PRs that change different declarations, and the merged lines
are right for both. A merge conflicts only when both PRs changed the same
declaration, which needs a person anyway.

## Rejected alternatives

- **Keep the joint pins and re-pin them after a merge with a script.** The
  script would set pins that nobody read against.
- **Per-declaration pins inside the directive.** A Verso directive's
  arguments are one line, so they would still conflict.
- **A pins file beside each document.** Lake would have to treat the
  directory as an input of the whole library, so a change to one pin would
  rebuild every document.
- **One file per declaration.** It avoids the conflicts too, but scatters
  more than 3,000 files.
- **Mergify's conflict resolution.** It cannot compute a fingerprint, and
  its `union` strategy would keep both stale values.
