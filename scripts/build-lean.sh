#!/usr/bin/env bash
# Build the Lean package in lean/ (ADR-2026-11-15-1905). Building it runs the
# Lean tests and the axiom check (ADR-2026-11-15-1906).
# Usage: scripts/build-lean.sh
# Every Lake run in lean/, in hooks, CI or by hand, goes through this script
# or applies its guards.
set -euo pipefail

if [[ $# -gt 0 ]]; then
    echo "Usage: $0" >&2
    exit 2
fi

# Git runs hooks with GIT_DIR, GIT_INDEX_FILE and similar variables set to
# this repository. Lake runs git inside its package clones, and with those
# variables set its git commands would act on this repository instead.
for var in $(git rev-parse --local-env-vars); do
    unset "$var"
done

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)

# Lake treats a package as cloned when its `.git` exists. If that `.git` is
# broken, git skips it and climbs to this repository. The ceiling stops git
# at the package directory, so Lake's git calls fail instead.
export GIT_CEILING_DIRECTORIES="$repo_root/lean/.lake/packages"

# Lakefiles and elaboration run arbitrary code; keep CI tokens away from them.
unset GH_TOKEN GITHUB_TOKEN

# A module that Lake restores from its artifact cache replays no messages,
# so the axiom check's success line below would be missing. The variable
# turns the cache off unless the lakefile turns it on.
export LAKE_ARTIFACT_CACHE=false

if ! command -v elan >/dev/null && [[ -x "$HOME/.elan/bin/elan" ]]; then
    PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v elan >/dev/null; then
    echo "elan is not installed; see https://github.com/leanprover/elan" >&2
    exit 1
fi

cd "$repo_root/lean"
# Every warning fails the build, a `sorry` inside an `example` included
# (ADR-2026-11-15-1906). Plausible, the one dependency, builds without
# warnings at its pinned tag (ADR-2026-11-15-1905). The check is named too,
# so it is built for the current sources even if it is no default target.
lake build --wfail
lake build --wfail MojoGrimoireCheck
# The second build must not have rebuilt what the first one built: two
# targets that build one module from different files would make the check
# pass on one file while the executable runs the other.
lake build --no-build

# The axiom check logs a line that starts with `#check_axioms passed:` only
# when it ran and passed. A macro, elaborator or syntax that takes
# `#check_axioms` over stops the check from running without failing the
# build (#537). The line is read from the log that Lake keeps for the check's
# module alone, since any module can print text to Lake's output.
python3 -I - .lake/build/lib/lean/MojoGrimoireCheck.trace <<'PY'
import json, re, sys
try:
    log = json.load(open(sys.argv[1]))["log"]
except (OSError, ValueError, KeyError) as e:
    sys.exit(f"Cannot read the axiom check's log: {e}")
line = re.compile(r"MojoGrimoireCheck\.lean:\d+:\d+: #check_axioms passed: ")
if not any(e.get("level") == "info" and line.match(e.get("message", "")) for e in log):
    sys.exit("The axiom check in MojoGrimoireCheck.lean did not report that it passed (ADR-2026-11-15-1906)")
PY

# Lean code can add a declaration that the kernel never checked, for example
# under `debug.skipKernelTC`, and the axiom check would accept a proof of
# `False` made so (#545). leanchecker replays every safe declaration that the
# check's module imports, Lean's own included, into a fresh kernel. Without
# `--fresh` it replays each module on its own thread, and it crashed on two
# of the libraries. The replay takes minutes, and the conformance hook runs
# this script again after the lean-build hook, so a passing replay is
# recorded with the hash of the check's module and its imports, and skipped
# while that hash stays the same.
trace_hash=$(python3 -I -c 'import json, sys; t = json.load(open(sys.argv[1])); print(t["depHash"], *t["outputs"]["o"])' .lake/build/lib/lean/MojoGrimoireCheck.trace)
replayed=.lake/build/leanchecker-passed
if [[ "$(cat "$replayed" 2>/dev/null)" != "$trace_hash" ]]; then
    rm -f "$replayed"
    lake env leanchecker --fresh MojoGrimoireCheck
    echo "$trace_hash" > "$replayed"
fi

# In CI, the counts of the Lean checks go to the job summary
# (ADR-2026-11-15-1903).
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    python3 -I "$repo_root/scripts/suite_summary.py" lean "$repo_root/lean"
fi
