#!/usr/bin/env bash
# Check the pinned statements against the manifest of the base commit
# (docs/decisions/lean-model-trust.md#pinned-statements). It builds proofs/,
# then runs the base commit's copies of check_pinned_statements.py and
# pinned_statements.lean, so that a PR that changes them is judged by the
# old rules; a base without them, before the check existed, uses the
# working tree's. This wrapper, build-proofs.sh and the CI and hook config
# come from the PR: Mergify leaves a PR that edits them for the human to
# queue (docs/decisions/lean-model-trust.md#who-approves).
# Usage: scripts/check-pinned-statements.sh [--add [NAME...] | --prune]
# The base is $PINNED_BASE, which CI sets to the merge's first parent, or
# else the merge base of origin/main and the commit being made: while a
# merge is being committed, HEAD is still the branch's old tip, so the base
# is taken from the commit being merged in (MERGE_HEAD), which takes main's
# own changes to pinned statements into account.
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
cd "$repo_root"
if [[ -z "${PINNED_BASE:-}" ]]; then
    tip=HEAD
    if merging=$(git rev-parse -q --verify MERGE_HEAD); then
        tip=$merging
    fi
    PINNED_BASE=$(git merge-base origin/main "$tip")
fi
base=$(git rev-parse --verify "$PINNED_BASE^{commit}")

# Like build-proofs.sh, find elan where its installer puts it.
if ! command -v elan >/dev/null && [[ -x "$HOME/.elan/bin/elan" ]]; then
    PATH="$HOME/.elan/bin:$PATH"
fi

scripts/build-proofs.sh --build-only

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in check_pinned_statements.py pinned_statements.lean; do
    if git cat-file -e "$base:scripts/$file" 2>/dev/null; then
        git show "$base:scripts/$file" >"$tmp/$file"
    else
        cp "scripts/$file" "$tmp/$file"
    fi
done
python3 -I "$tmp/check_pinned_statements.py" --base "$base" \
    --lean-script "$tmp/pinned_statements.lean" "$@"
