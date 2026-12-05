"""Checks the pinned statements against the manifest of the base commit
(docs/decisions/lean-model-trust.md#pinned-statements).

Usage: check_pinned_statements.py --base REF --lean-script FILE [--add NAME...]

`scripts/check-pinned-statements.sh` runs the copy of this file, and of
`scripts/pinned_statements.lean`, that the base commit holds, after building
`lean/`. The manifest, `docs/pinned-statements.json`, maps each pinned
declaration to the fingerprints it may have, each with the declaration's
text for that fingerprint:

    {"MojoGrimoire.Soundness.Allowed":
        [{"fingerprint": "123", "source": "def Allowed ..."}]}

The check fails when:

- a declaration that the base's manifest pins is gone, or its fingerprint
  is not one that the base's manifest allows for it: a pinned statement
  changes only after a PR that adds its new fingerprint to the manifest;
- a declaration that the head's manifest pins has a fingerprint or text that
  its entry there does not hold;
- the PR adds a fingerprint to a pinned declaration, or unpins one, and
  changes any file other than the manifest.

Pinning a new declaration, dropping a fingerprint that no longer holds and
refreshing the text of a fingerprint are allowed in any PR. `--add NAME`
writes the current fingerprint and text of each NAME into the manifest and
does not check; with no NAME, it refreshes the text of every current
fingerprint.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

MANIFEST = "docs/pinned-statements.json"


def normalize(source):
    """The text of a declaration without its doc comment, with each run of
    white space made one space."""
    source = re.sub(r"\A\s*/--.*?-/", "", source, flags=re.DOTALL)
    return " ".join(source.split())


def entry_for(entries, fingerprint):
    """The entry of `entries` with `fingerprint`, or None."""
    return next((e for e in entries if e["fingerprint"] == fingerprint), None)


def judge(base, head, facts, changed, manifest=MANIFEST):
    """The errors of a change, given the base's and the head's manifests,
    the facts of the head's Lean and the paths that the change touches."""
    errors = []
    for name, allowed in sorted(base.items()):
        fact = facts.get(name)
        if fact is None:
            errors.append(f"{name} is pinned on the base and no longer exists")
        elif entry_for(allowed, fact["fingerprint"]) is None:
            errors.append(
                f"{name} ({fact['file']}:{fact['line']}) has a statement that "
                f"the base's manifest does not allow; first land a PR that "
                f"changes only {manifest} and adds its fingerprint "
                f"{fact['fingerprint']}. It now reads:\n{fact['source']}"
            )
    for name, allowed in sorted(head.items()):
        fact = facts.get(name)
        if fact is None:
            errors.append(f"{name} is pinned in {manifest} and does not exist")
            continue
        entry = entry_for(allowed, fact["fingerprint"])
        if entry is None:
            errors.append(
                f"{name} has fingerprint {fact['fingerprint']}, which its "
                f"entry in {manifest} does not list"
            )
        elif normalize(entry["source"]) != normalize(fact["source"]):
            errors.append(
                f"the text of {name} in {manifest} is stale; refresh it with "
                f"--add and no names"
            )
    loosened = sorted(name for name in base if name not in head)
    for name, allowed in head.items():
        before = {e["fingerprint"] for e in base.get(name, [])}
        if name in base and any(e["fingerprint"] not in before for e in allowed):
            loosened.append(name)
    others = sorted(path for path in changed if path != manifest)
    if loosened and others:
        errors.append(
            f"this change allows a new statement for {', '.join(sorted(loosened))}, "
            f"so it may change only {manifest}, but it also changes "
            f"{', '.join(others)}"
        )
    return errors


def git(*args):
    return subprocess.run(
        ["git", *args], check=True, capture_output=True, text=True
    ).stdout


def base_manifest(base):
    try:
        return json.loads(git("show", f"{base}:{MANIFEST}"))
    except subprocess.CalledProcessError:
        return {}


def lean_facts(root, script, names):
    """The facts of `names` from the built model, by `script`."""
    env = dict(os.environ)
    for var in git("rev-parse", "--local-env-vars").split():
        env.pop(var, None)
    for var in ("GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(var, None)
    env["LAKE_ARTIFACT_CACHE"] = "false"
    env["GIT_CEILING_DIRECTORIES"] = os.path.join(root, "lean", ".lake", "packages")
    with tempfile.TemporaryDirectory() as tmp:
        env["PINNED_NAMES"] = os.path.join(tmp, "names")
        env["PINNED_OUT"] = os.path.join(tmp, "facts.json")
        with open(env["PINNED_NAMES"], "w") as f:
            f.write("".join(f"{n}\n" for n in sorted(names)))
        subprocess.run(
            ["lake", "env", "lean", os.path.abspath(script)],
            cwd=os.path.join(root, "lean"),
            env=env,
            check=True,
        )
        with open(env["PINNED_OUT"]) as f:
            return json.load(f)


def write_manifest(path, head, facts, add):
    for name in add:
        fact = facts.get(name)
        if fact is None:
            sys.exit(f"{name} is not a declaration")
        entries = head.setdefault(name, [])
        if entry_for(entries, fact["fingerprint"]) is None:
            entries.append({"fingerprint": fact["fingerprint"], "source": ""})
    for name, entries in head.items():
        fact = facts.get(name)
        entry = fact and entry_for(entries, fact["fingerprint"])
        if entry is not None:
            entry["source"] = fact["source"]
    with open(path, "w") as f:
        json.dump(dict(sorted(head.items())), f, indent=2, ensure_ascii=False)
        f.write("\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", required=True)
    parser.add_argument("--lean-script", required=True)
    parser.add_argument("--add", nargs="*")
    args = parser.parse_args()
    root = git("rev-parse", "--show-toplevel").strip()
    os.chdir(root)
    base = base_manifest(args.base)
    with open(MANIFEST) as f:
        head = json.load(f)
    names = set(base) | set(head) | set(args.add or [])
    facts = lean_facts(root, args.lean_script, names)
    if args.add is not None:
        write_manifest(MANIFEST, head, facts, args.add)
        return
    changed = git("diff", "--name-only", args.base).split()
    errors = judge(base, head, facts, changed)
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        sys.exit(1)
    print(f"{len(head)} pinned statements match the manifest of {args.base}")


if __name__ == "__main__":
    main()
