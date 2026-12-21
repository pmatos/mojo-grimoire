# Current decisions: the published explorer

This page continues [conformance.md](conformance.md#the-explorer) with the
copy of the explorer that the spec's site publishes.

## The published explorer

The human asked on 2026-12-21 for the explorer to be published beside the
spec, at `explorer/` of the site, and for the spec's introduction to point
to it. GitHub Pages serves only files, so the published copy has no
server. `scripts/explorer_static.py OUT` writes it: the page, marked as
the published copy by a `<meta name="explorer-mode" content="static">`
line, its scripts and styles, and the answers of the explorer's GET API as
JSON files under `OUT/api/`: `info`, `spec`, `examples`, one
`example/NAME` per suite program and one `entry/ID` per decision-log
entry.

For each suite program it also writes `run/NAME`, the answer that Run
gives for it at the default level. Its compiler side is the program's
record, marked `recorded`, since the site runs no compiler. Its model side
is a run of the model when the site is built, and its verdict compares the
two as the local explorer does. A program with no record gets an `error`
result that says so, and no verdict.

The page reads the files in place of the API. Run answers only for a
suite program loaded from Examples, unedited, at the default level with no
fuel. Anything else says that this copy runs only the suite's programs,
and points to the local explorer. Sweep and Fuel are hidden. The page
links into the spec at `..`, the site's root, on the same origin; the
spec's frame stays sandboxed. Nothing on the site runs a program that a
visitor writes.

The suite's programs are the repository's own, so the export runs the
model on them directly, with a timeout, and not through the local
explorer's limits and reaper: starting a process that way costs more than
the model's run. Its pane is the one `run_on_model` gives, but that the
program is named `program.mojo` wherever the model prints its path. The
suite's 17,463 programs, cases files expanded, take about 80 seconds on
four cores and about 52 MB of files.

`.github/workflows/pages.yml` restores `main`'s last Lean build as
`ci.yml` does, builds the model with `scripts/build-lean.sh`, renders the
spec, then writes the explorer to `html-multi/explorer`. GitHub Pages
sends `Access-Control-Allow-Origin: *`, so the spec's sandboxed frame can
still load the spec's own fonts and search data, as the local spec server
allows it.

Open: the human asked on 2026-12-21 for live runs of a visitor's own
program, through a sandboxed service, and chose Google Cloud Run's free
tier over one of their own servers. When that service exists, the page
sends Run there and keeps these files for the examples.

Rejected: serving the published page from the local explorer's server. It
runs arbitrary code, listens on 127.0.0.1 only and needs a session's
token.
