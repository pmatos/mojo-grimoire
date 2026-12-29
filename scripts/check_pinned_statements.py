"""Checks the pinned statements against the manifest of the base commit
(docs/decisions/lean-model-trust.md#pinned-statements).

Usage: check_pinned_statements.py --base REF --lean-script FILE
           [--add [NAME...] | --prune]
       check_pinned_statements.py --approved

`scripts/check-pinned-statements.sh` runs the copy of this file, and of
`scripts/pinned_statements.lean`, that the base commit holds, after
building `proofs/`, and with it the model. The manifest is the JSON files
of `docs/pinned-statements/`, one per area of the model, such as
`Soundness.json`, so that each stays within the file-size budget. Each
lists under `pinned` the statements that each pinned declaration may have,
each a fingerprint with the declaration's text, and under `unpinned` the
definitions that the pinned ones refer to and that are left out on purpose:

    {"pinned": {"MojoGrimoire.Soundness.Allowed":
                   [{"fingerprint": "123", "source": "def Allowed ..."}]},
     "unpinned": ["MojoGrimoire.Check.checkProgram"]}

A statement is a fingerprint together with its text, without comments and
with each run of white space made one space. The check fails when:

- a declaration that the base's manifest pins is gone, or its statement is
  not one that the base's manifest lists for it: a pinned statement changes
  only after a PR that adds the new statement to the manifest;
- a declaration that the head's manifest pins has a statement that its
  entry there does not list;
- the head's manifest pins a declaration that the base's does not, and lists
  for it any statement other than its current one;
- a pinned declaration refers to a definition of the model that the head's
  manifest neither pins nor lists as unpinned;
- the PR adds a statement to a pinned declaration, unpins one or adds a
  name to `unpinned`, and changes any file other than the manifest, unless
  the base has no manifest: the PR that adds it is the human's to queue.

`--add NAME...` pins each NAME with its current statement, in the file of
its area; with no NAME, it adds the current statement of every pinned
declaration whose statement is not listed. `--prune` drops every statement
that is not current. Neither checks. A file may be split into others in
the directory by hand: a name may be in any one of its files.

`--approved` needs no base. `scripts/build-proofs.sh`, and so the nightly
run of the proofs, ends with it. It fails when a declaration that a file
`Soundness*.json` pins, a soundness theorem or a definition that says what
the theorems mean, is gone or has a text that its entry does not list. It
ignores fingerprints, which also change when the model's syntax grows, and
the files of the model's own areas, such as `Core.json`.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

MANIFEST = "docs/pinned-statements"


def empty():
    return {"pinned": {}, "unpinned": []}


def normalize(source):
    """The text of a declaration without its comments, with each run of
    white space made one space."""
    source = re.sub(r"/-.*?-/", " ", source, flags=re.DOTALL)
    source = re.sub(r"--[^\n]*", " ", source)
    return " ".join(source.split())


def statement(entry):
    """The statement that a manifest entry or a fact holds."""
    return (entry["fingerprint"], normalize(entry["source"]))


def listed(entries):
    return {statement(e) for e in entries}


def loosened(base, head):
    """The names for which `head` allows more than `base`."""
    names = {n for n in base["pinned"] if n not in head["pinned"]}
    for name, entries in head["pinned"].items():
        if name in base["pinned"] and listed(entries) - listed(base["pinned"][name]):
            names.add(name)
    names |= set(head["unpinned"]) - set(base["unpinned"])
    return sorted(names)


def judge(base, head, facts, changed, manifest=MANIFEST):
    """The errors of a change, given the base's and the head's manifests,
    the facts of the head's Lean and the paths that the change touches. A
    base without a manifest, from before the check, is the empty one, and
    the PR that adds the manifest may also change other files."""
    errors = []
    first = base is None
    base = base or empty()
    for name, entries in sorted(base["pinned"].items()):
        fact = facts.get(name)
        if fact is None:
            errors.append(f"{name} is pinned on the base and no longer exists")
        elif statement(fact) not in listed(entries):
            errors.append(
                f"{name} ({fact['file']}:{fact['line']}) has a statement that "
                f"the base's manifest does not list; first land a PR that "
                f"changes only {manifest}/ and adds it (--add {name}). It now "
                f"reads, with fingerprint {fact['fingerprint']}:\n{fact['source']}"
            )
    pinned = head["pinned"]
    unpinned = set(head["unpinned"])
    for name, entries in sorted(pinned.items()):
        fact = facts.get(name)
        if fact is None:
            errors.append(f"{name} is pinned in {manifest}/ and does not exist")
            continue
        if statement(fact) not in listed(entries):
            errors.append(
                f"{name} has a statement that its entry in {manifest}/ does "
                f"not list (fingerprint {fact['fingerprint']})"
            )
        if name not in base["pinned"] and len(entries) != 1:
            errors.append(
                f"{name} is pinned for the first time, so its entry in "
                f"{manifest}/ lists only its current statement"
            )
        if name in unpinned:
            errors.append(f"{name} is both pinned and unpinned in {manifest}/")
        for ref in fact.get("refs", []):
            if ref not in pinned and ref not in unpinned:
                errors.append(
                    f"{name} refers to {ref}, which {manifest}/ neither pins "
                    f"nor lists as unpinned; pin it (--add {ref})"
                )
    others = sorted(p for p in changed if not p.startswith(manifest + "/"))
    names = loosened(base, head)
    if names and others and not first:
        errors.append(
            f"this change allows more for {', '.join(names)}, so it may "
            f"change only {manifest}/, but it also changes {', '.join(others)}"
        )
    return errors


def judge_approved(files, facts):
    """The errors of the soundness statements that the manifest's files, by
    path, pin, given the facts of the Lean; and how many they are."""
    errors, count = [], 0
    for path, data in sorted(files.items()):
        if not os.path.basename(path).startswith("Soundness"):
            continue
        for name, entries in sorted(data.get("pinned", {}).items()):
            count += 1
            fact = facts.get(name)
            if fact is None:
                errors.append(f"{name} is pinned in {path} and does not exist")
            elif normalize(fact["source"]) not in {
                normalize(e["source"]) for e in entries
            }:
                errors.append(
                    f"{name} ({fact['file']}:{fact['line']}) does not read as "
                    f"the human approved it in {path}. It now reads:\n"
                    f"{fact['source']}"
                )
    if not count:
        errors.append(f"no file {MANIFEST}/Soundness*.json pins a statement")
    return errors, count


def git(*args):
    return subprocess.run(
        ["git", *args], check=True, capture_output=True, text=True
    ).stdout


def merge(files):
    """The manifest that the files, by path, make up together, and the path
    of the file that holds each name."""
    out, where = empty(), {}
    for path, data in sorted(files.items()):
        for name in [*data.get("pinned", {}), *data.get("unpinned", [])]:
            if name in where:
                sys.exit(f"{name} is in both {where[name]} and {path}")
            where[name] = path
        out["pinned"].update(data.get("pinned", {}))
        out["unpinned"].extend(data.get("unpinned", []))
    return out, where


def manifest_files(paths, read):
    return {p: json.loads(read(p)) for p in paths if p.endswith(".json")}


def base_manifest(base):
    paths = git("ls-tree", "--name-only", base, "--", f"{MANIFEST}/").split()
    files = manifest_files(paths, lambda p: git("show", f"{base}:{p}"))
    return merge(files)[0] if files else None


def head_files():
    paths = [f"{MANIFEST}/{p}" for p in sorted(os.listdir(MANIFEST))]
    return manifest_files(paths, lambda p: open(p).read())


def head_manifest():
    return merge(head_files())


def lean_facts(root, script, names):
    """The facts of `names` from the built proofs and model, by `script`."""
    env = dict(os.environ)
    for var in git("rev-parse", "--local-env-vars").split():
        env.pop(var, None)
    for var in ("GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(var, None)
    env["LAKE_ARTIFACT_CACHE"] = "false"
    env["GIT_CEILING_DIRECTORIES"] = os.pathsep.join(
        os.path.join(root, package, ".lake", "packages")
        for package in ("lean", "proofs")
    )
    with tempfile.TemporaryDirectory() as tmp:
        env["PINNED_NAMES"] = os.path.join(tmp, "names")
        env["PINNED_OUT"] = os.path.join(tmp, "facts.json")
        with open(env["PINNED_NAMES"], "w") as f:
            f.write("".join(f"{n}\n" for n in sorted(names)))
        subprocess.run(
            ["lake", "env", "lean", script],
            cwd=os.path.join(root, "proofs"),
            env=env,
            check=True,
        )
        with open(env["PINNED_OUT"]) as f:
            return json.load(f)


def current(fact):
    return {"fingerprint": fact["fingerprint"], "source": fact["source"]}


def update_manifest(head, where, facts, add, prune):
    pinned = head["pinned"]
    for name in add or []:
        if facts.get(name) is None:
            sys.exit(f"{name} is not a declaration")
        pinned.setdefault(name, [])
    for name in sorted(pinned):
        fact = facts.get(name)
        if fact is None:
            continue
        if prune:
            pinned[name] = [e for e in pinned[name] if statement(e) == statement(fact)]
        elif (add == [] or name in add) and statement(fact) not in listed(pinned[name]):
            pinned[name].append(current(fact))
    files = {}
    for name in [*pinned, *head["unpinned"]]:
        path = where.get(name, f"{MANIFEST}/{name.split('.')[1]}.json")
        files.setdefault(path, empty())
        if name in pinned:
            files[path]["pinned"][name] = pinned[name]
        else:
            files[path]["unpinned"].append(name)
    for path, data in sorted(files.items()):
        with open(path, "w") as f:
            out = {
                "pinned": dict(sorted(data["pinned"].items())),
                "unpinned": sorted(data["unpinned"]),
            }
            json.dump(out, f, indent=2, ensure_ascii=False)
            f.write("\n")


def report(errors):
    """Prints the errors and exits, if there are any."""
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        sys.exit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base")
    parser.add_argument(
        "--lean-script",
        default=os.path.join(os.path.dirname(__file__), "pinned_statements.lean"),
    )
    parser.add_argument("--approved", action="store_true")
    parser.add_argument("--add", nargs="*")
    parser.add_argument("--prune", action="store_true")
    args = parser.parse_args()
    if args.approved == (args.base is not None):
        parser.error("give either --base or --approved")
    if args.approved and (args.add is not None or args.prune):
        parser.error("--approved only checks")
    script = os.path.abspath(args.lean_script)
    root = git("rev-parse", "--show-toplevel").strip()
    os.chdir(root)
    if args.approved:
        files = head_files()
        facts = lean_facts(root, script, merge(files)[0]["pinned"])
        errors, count = judge_approved(files, facts)
        report(errors)
        print(f"{count} soundness statements read as the human approved them")
        return
    base = base_manifest(args.base)
    head, where = head_manifest()
    names = set((base or empty())["pinned"]) | set(head["pinned"]) | set(args.add or [])
    facts = lean_facts(root, script, names)
    if args.add is not None or args.prune:
        update_manifest(head, where, facts, args.add, args.prune)
        return
    changed = git("diff", "--name-only", args.base).split()
    report(judge(base, head, facts, changed))
    print(f"{len(head['pinned'])} pinned statements match the manifest of {args.base}")


if __name__ == "__main__":
    main()
