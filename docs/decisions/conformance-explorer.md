# Current decisions: the published explorer

This page continues [conformance.md](conformance.md#the-explorer) with how
the explorer admits requests and ends their processes, and with the copy of
it that the spec's site publishes.

## The gate and the reaper

The gate admits a whole request, a run or a sweep, or refuses it at once
with a 503. The processes of the requests that it admitted wait for one of
`--jobs` slots, so an admitted request always finishes. While the gate
counted processes, two sweeps and three runs at once left one of the sweeps
with a 503 partway through (#374).

The reaper kills each child of the server that is not a live run, and
holds the lock without which no run can start. So it never waits there for a
process to die. One that SIGKILL does not end yet, in uninterruptible sleep,
is reaped by a later round, a few seconds apart.

The reaper spares nothing, which has two effects on what a run does:

- With crash reports on, `mojo build` starts a `modular-crashpad-handler`
  that outlives the build, and the reaper kills it. The wrapper of
  `scripts/install-mojo.sh` turns them off, so the explorer collects no crash
  report when the compiler crashes. The page shows the build's exit code and
  messages. To get a report, build the program outside the explorer, without
  the wrapper. Rejected: sparing the handler by its name, which any program can
  take, and would then outlive its run.
- A program that detaches a worker with a double fork and then waits for it
  can lose the worker while it runs, since the worker is by then a child of
  the server, and a round comes every few seconds and after each run. No
  program of the suite does this; run such a program outside the explorer.
  Rejected: sparing an orphan until the run that started it ends. Only the
  marker in its environment names that run, and a process can copy the marker
  of another run and so outlive its own.

## The sandbox

The human ruled on 2026-12-29 that the explorer runs programs in a sandbox,
approved bubblewrap for it, and ruled that without it the explorer refuses
to run and says what to install (#2521). So the local explorer works only on
Linux. `scripts/explorer_sandbox.py` puts `bwrap` before every build,
program and model run, on both explorers. At start each server checks that
a sandbox can be made, and exits when it cannot.

Inside, a process sees:

- `/usr` and what finds libraries in `/etc`, read-only
- the compiler's installation, or the model's executable, read-only
- the run's temporary directory, the only place on disk it can write to
- `/tmp`, `/dev/shm` and the compiler's cache, each empty, in memory and at
  most 256 MB

It has no network, sees no process of the outside, and gets a fresh
environment. The limits, the marker and the reaper above still hold.

`bwrap` exits with 1 when it cannot start a command, and the model exits
with 1 when it rejects a program. So the explorer reads `bwrap`'s own
report on a pipe, and a run that never started is an error, not a result.

The compiler's cache used to last between local runs. Each build now starts
with an empty one, which takes a few seconds more. Rejected: sharing it,
since one program could then change what a later build reads.

`explorer_static.py` runs only the repository's own programs, on the model,
so it uses no sandbox.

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

With a run service, `--service URL` adds
`<meta name="explorer-service" content="URL">` to the page and offers every
level. The page then sends Run and Sweep there for any program, with no
credentials, and still reads its examples from the files. `pages.yml`
passes the repository variable `EXPLORER_SERVICE_URL`; without it the page
is as above.

## The run service

The human asked on 2026-12-21 for live runs of a visitor's own program
through a sandboxed service, and chose Google Cloud Run's free tier over
one of their own servers. Compiler Explorer has Mojo, but only releases
and a moving nightly, not the pin, and it cannot run the model.

`scripts/explorer_service.py` serves `POST /api/run` and `POST /api/sweep`
with the local explorer's own code, and `GET /health` (not `/healthz`:
Cloud Run keeps every path that ends in z for itself). It answers only
the page's origin, `https://p.ocmatos.com` (`Origin`, with CORS for it
alone), and refuses a body over 32 KB or a program over 16 KB. Each run
has the local explorer's sandbox, guards and reaper, with tighter limits: 60 s to
build, 10 s to run, 10 s for the model, 64 KB of output, 4 GiB of address
space (the model's runtime reserves more than 2 GiB and cannot start
under that), 64 MB files and 256 more tasks. A budget refuses a client,
by the address Cloud Run's front end adds last to `X-Forwarded-For`, more
than 20 runs in 10 minutes, and everyone more than 1,000 a day; a sweep
costs five. One build takes about 3.5 s and 300 MB, so 1,000 runs a day
at 1 vCPU and 2 GiB stays within the free tier's 180,000 vCPU-seconds and
360,000 GiB-seconds a month. The budget is per instance and starts afresh
when an instance does, so it bounds use only roughly; a budget alert of 1
in the billing currency tells the human when it does not.

`deploy/explorer/Dockerfile` builds the image: Ubuntu 24.04 by digest,
gcc for the compiler's link step, bubblewrap, the pinned Mojo installed by
`scripts/install-mojo.sh`, the model that the workflow built, and the
scripts and suite. It runs as `nobody`, with `HOME=/tmp`, and cannot write
to the compiler's home. `MOJO_GRIMOIRE_CACHE_DIR=.mojo-cache`, which the
wrapper passes on, puts the compiler's cache in the temporary directory of
each run, removed after it. Rejected: one cache for all runs, which would
make repeated builds faster, but which a visitor's program, run as the same
user, could change for the builds of others.

`.github/workflows/explorer-service.yml` builds it on a push to `main` that
changes what it holds, and by hand, once the project exists. Its build
job may only read the repository; its deploy job, the only one with
`id-token: write`, runs no code from the repository. It deploys the
service `explorer` with Cloud Run's first generation, which runs the
container in gVisor, as the service account `explorer-run`, which has no
roles. All of its traffic goes to the project's default VPC network, which
has no route out, so a program cannot reach the internet. One instance at
most, one request at a time, 1 vCPU, 2 GiB, 120 s a request.

The human runs `deploy/explorer/setup-gcp.sh` once, in Cloud Shell. It
makes the project and links billing, the image repository, the two
service accounts, workload identity federation that lets only a workflow
of this repository on `main` deploy, with no key, and the budget alert. It
prints the repository variables `GCP_PROJECT`, `GCP_REGION`,
`GCP_WIF_PROVIDER`, `GCP_DEPLOY_SA` and `GCP_RUN_SA`; after the first deploy
the human adds `EXPLORER_SERVICE_URL`.

Rejected: a server of the human's own (they chose Cloud Run); Compiler
Explorer, for the reasons above; running the model in the visitor's
browser through WebAssembly, which still leaves the compiler without a
place to run.

Rejected: serving the published page from the local explorer's server. It
runs arbitrary code, listens on 127.0.0.1 only and needs a session's
token.
