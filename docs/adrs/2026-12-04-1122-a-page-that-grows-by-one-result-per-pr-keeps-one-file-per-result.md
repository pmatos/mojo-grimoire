# A page that grows by one result per PR keeps one file per result

Status: accepted
Tier: direction; area: process

## Decision

- A decision page to which most PRs of an epic add a paragraph keeps each
  result in a file of its own, `docs/decisions/PAGE/RESULT.md`, named after
  the result. The page itself keeps what holds for all its results and an
  index: one line per result, a link to its file, in reading order.
- A PR that proves or rules a new result adds its file and one line to the
  index. It edits another result's file only when it changes that result.
- The index is written by hand. Its order is a choice of the reader's path,
  like the order of the spec's sections.
- `docs/decisions/semantics-soundness.md` is the first page split this way,
  into `docs/decisions/semantics-soundness/`. Another page follows when it
  grows the same way.
- Only a page directly under `docs/decisions/` is an area page, so ADRs are
  cited from the page, never only from a result file.

The human ruled this on 2026-12-04 (#525).

## Why

Nearly every soundness PR of epics #30 and #38 added a paragraph to the same
page, often after the same sentence. Two such PRs conflicted on every merge,
and one hand-merged conflict left a broken sentence on the page. With one
file per result, two PRs touch different files, and their index lines are
one line each, easy to merge.

## Rejected alternatives

- **Keeping one page.** Each PR goes on resolving the same conflict by hand.
- **Recording the split only on the page.** The layout binds every future PR
  on every split page, so it is a direction decision for an ADR.
- **An index generated from the files.** It would order the results by file
  name, and needs a script and a hook for freshness.
