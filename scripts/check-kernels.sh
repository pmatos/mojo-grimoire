#!/usr/bin/env bash
# Check the model's proofs with every kernel that Lean bundles, besides its
# own: leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron
# (docs/decisions/lean-model-trust.md#independent-kernels). The nightly
# workflow kernels.yml runs it on main through the manual-stage hook
# `kernels`.
# Usage: scripts/check-kernels.sh [--no-sandbox]
# `lake check` runs the kernels in a bwrap sandbox; --no-sandbox passes it
# --inadvisably-no-sandbox, for a machine without bwrap.
set -euo pipefail

sandbox=()
case "${1-}" in
    "") ;;
    --no-sandbox) sandbox=(--inadvisably-no-sandbox) ;;
    *)
        echo "Usage: $0 [--no-sandbox]" >&2
        exit 2
        ;;
esac

repo_root=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)

# Every guard and check of the build first, the axiom check included.
"$repo_root/scripts/build-lean.sh"

# The guards of scripts/build-lean.sh, for the Lake runs below.
for var in $(git rev-parse --local-env-vars); do
    unset "$var"
done
export GIT_CEILING_DIRECTORIES="$repo_root/lean/.lake/packages"
unset GH_TOKEN GITHUB_TOKEN
export LAKE_ARTIFACT_CACHE=false
if ! command -v elan >/dev/null && [[ -x "$HOME/.elan/bin/elan" ]]; then
    PATH="$HOME/.elan/bin:$PATH"
fi

cd "$repo_root/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# One module that imports every module of the library MojoGrimoire, where
# every soundness proof lives. The library imports nothing of Lean beyond
# Init, so its export holds the model and Init; the export of every
# library, which brings in all of Lean through the tests' imports, ran
# nanoda out of 14 GB of memory.
(
    cd MojoGrimoire
    find . -name '*.lean' -print | LC_ALL=C sort |
        sed -e 's#^\./##' -e 's#\.lean$##' -e 's#/#.#g' -e 's#^#import MojoGrimoire.#'
) >"$tmp/KernelRoot.lean"
lake env lean --root="$tmp" "$tmp/KernelRoot.lean" -o "$tmp/KernelRoot.olean"
# shellcheck disable=SC2016 # $1 and $LEAN_PATH expand in the inner shell.
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec leanexport KernelRoot' sh "$tmp" \
    >"$tmp/export.ndjson"

# Lean's kernel and the five bundled checkers replay the export; lake check
# also fails on any axiom beyond propext, Classical.choice and Quot.sound.
lake check --paranoid --from-export "$tmp/export.ndjson" "${sandbox[@]}"
