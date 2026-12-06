#!/usr/bin/env bash
# Check the pinned statements against the manifest of the base commit
# (docs/decisions/lean-model-trust.md#pinned-statements). It builds lean/,
# then runs the base commit's copies of check_pinned_statements.py and
# pinned_statements.lean, so that a PR cannot change how it is judged; a
# base without them, before the check existed, uses the working tree's.
# Usage: scripts/check-pinned-statements.sh [--add [NAME...]]
# The base is $PINNED_BASE, which CI sets to the merge's first parent, or
# else the merge base of HEAD and origin/main.
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
cd "$repo_root"
base=$(git rev-parse --verify "${PINNED_BASE:-$(git merge-base origin/main HEAD)}^{commit}")

scripts/build-lean.sh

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
