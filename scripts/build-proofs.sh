#!/usr/bin/env bash
# Build the proofs in proofs/ (ADR-2026-12-13-1321): the package of the
# soundness proofs and their lemmas, which imports the model in lean/.
# Building it runs the proofs' tests and the axiom check of the proofs and
# the model (ADR-2026-11-15-1906). Pull requests and the merge queue never
# run it; the nightly workflow proofs.yml does, through the manual hook
# `proofs`. It applies the guards of scripts/build-lean.sh. It ends with the
# check that the soundness statements still read as the human approved them
# (docs/decisions/lean-model-trust.md#every-night).
# Usage: scripts/build-proofs.sh [--build-only]
# --build-only stops after the build and its axiom check.
set -euo pipefail

build_only=false
if [[ "${1:-}" == --build-only ]]; then
    build_only=true
    shift
fi
if [[ $# -gt 0 ]]; then
    echo "Usage: $0 [--build-only]" >&2
    exit 2
fi

# As in build-lean.sh: Lake's git commands must not act on this repository.
for var in $(git rev-parse --local-env-vars); do
    unset "$var"
done

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)

export GIT_CEILING_DIRECTORIES="$repo_root/lean/.lake/packages:$repo_root/proofs/.lake/packages"

# Lakefiles and elaboration run arbitrary code; keep CI tokens away from them.
unset GH_TOKEN GITHUB_TOKEN

# A module restored from Lake's artifact cache replays no messages, so the
# axiom check's success line below would be missing.
export LAKE_ARTIFACT_CACHE=false

if ! command -v elan >/dev/null && [[ -x "$HOME/.elan/bin/elan" ]]; then
    PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v elan >/dev/null; then
    echo "elan is not installed; see https://github.com/leanprover/elan" >&2
    exit 1
fi

cd "$repo_root/proofs"
lake build --wfail
lake build --wfail MojoGrimoireProofsCheck
lake build --no-build

# The check logs `#check_axioms passed:` only when it ran and passed; read it
# from the log that Lake keeps for the check's module alone (#537).
python3 -I - .lake/build/lib/lean/MojoGrimoireProofsCheck.trace <<'PY'
import json, re, sys
try:
    log = json.load(open(sys.argv[1]))["log"]
except (OSError, ValueError, KeyError) as e:
    sys.exit(f"Cannot read the axiom check's log: {e}")
line = re.compile(r"MojoGrimoireProofsCheck\.lean:\d+:\d+: #check_axioms passed: ")
if not any(e.get("level") == "info" and line.match(e.get("message", "")) for e in log):
    sys.exit("The axiom check in MojoGrimoireProofsCheck.lean did not report that it passed (ADR-2026-11-15-1906)")
PY

if "$build_only"; then
    exit
fi

# Replay every declaration that the check imports into a fresh kernel (#545).
lake env leanchecker --fresh MojoGrimoireProofsCheck

# Last, so that a changed statement hides no failure above.
python3 -I "$repo_root/scripts/check_pinned_statements.py" --approved
