"""Checks the body of a PR that changes what a pinned statement allows
(docs/decisions/lean-model-trust.md#widening-a-fragment).

Usage: PR_BODY_FILE=FILE PR_BASE=REF check_pinned_pr_body.py

`.github/workflows/pr-body.yml` runs it on every PR, through the manual
hook `pinned-pr-body`, with the PR's body in a file and the merge's first
parent as the base. It passes a PR that loosens no pinned statement: one
that adds no statement to a declaration that the base pins, removes none
and adds no name to `unpinned`. Otherwise the body must have each section
of `.github/PULL_REQUEST_TEMPLATE/pinned-statements.md`, as a `###`
heading followed by text, and, unless "What it now covers" starts with
"No change in coverage":

- at least two `mojo` code blocks under "Newly covered" and one under
  "Still excluded";
- at least two numbers under "Conformance programs".

For each declaration `F` given a new statement that names `F.vN`, the
alias of a widening, the base must pin `F.vN` and `F.vN.contains`, whose
statement names `F.vN`, and "Only grows" must name `F.vN.contains`.
"""

import os
import re
import sys

from check_pinned_statements import (
    base_manifest,
    empty,
    git,
    head_manifest,
    listed,
    loosened,
    normalize,
)

SECTIONS = [
    "What it now covers",
    "Newly covered",
    "Still excluded",
    "Only grows",
    "Conformance programs",
    "Why",
]
NO_CHANGE = "No change in coverage"


def sections(body):
    """The text under each `###` heading of the body, without HTML
    comments, by heading."""
    body = re.sub(r"<!--.*?-->", "", body, flags=re.DOTALL)
    out, name = {}, None
    for line in body.splitlines():
        heading = re.match(r"###\s+(.*?)\s*#*\s*$", line)
        if heading:
            name = heading.group(1)
            out[name] = ""
        elif name is not None:
            out[name] += line + "\n"
    return {k: v.strip() for k, v in out.items()}


def mojo_blocks(text):
    return len(re.findall(r"^```mojo\s*$", text, flags=re.MULTILINE))


def widenings(base, head):
    """Each name given a new statement that names its version `.vN`, with
    the full name of that version."""
    found = {}
    for name in loosened(base, head):
        if name not in head["pinned"] or name not in base["pinned"]:
            continue
        short = name.rsplit(".", 1)[-1]
        old = listed(base["pinned"][name])
        for entry in head["pinned"][name]:
            if (entry["fingerprint"], normalize(entry["source"])) in old:
                continue
            match = re.search(rf"\b{re.escape(short)}\.v(\d+)\b", entry["source"])
            if match:
                found[name] = f"{name}.v{match.group(1)}"
    return found


def stated(name, source):
    """What the theorem `name` states: the text after `theorem NAME`, its
    binders and its `:`. Empty when `source` is not that theorem's."""
    # Lean prints theorem types without comments. Hide quoted text before
    # normalization so a "--" inside a string cannot hide a real reference.
    source = re.sub(r'"(?:\\.|[^"\\])*"|«[^»]*»', " ", source)
    head, _, rest = normalize(source).partition(f"theorem {name} ")
    if head:
        return ""
    depth = 0
    for i, char in enumerate(rest):
        if char in "([{⦃":
            depth += 1
        elif char in ")]}⦄":
            depth -= 1
        elif char == ":" and depth == 0:
            return rest[i + 1 :]
    return ""


def names_whole(identifier, text):
    """Whether `text` has `identifier` as a whole Lean identifier: `F.v1` is
    in neither `F.v10` nor `F.v1.contains`. `stated` removes quoted text."""
    part = r"\w'!?«»"
    whole = rf"(?<![{part}.]){re.escape(identifier)}(?!\.?[{part}])"
    return re.search(whole, text) is not None


def judge(base, head, body):
    """The errors of a PR's body, given the base's and the head's
    manifests."""
    names = loosened(base, head)
    if not names:
        return []
    found = sections(body)
    errors = [
        f"the body has no section `### {s}` with text under it"
        for s in SECTIONS
        if not found.get(s)
    ]
    if errors:
        form = (
            f"this PR changes what {', '.join(names)} may say, so its body "
            f"follows .github/PULL_REQUEST_TEMPLATE/pinned-statements.md"
        )
        return [form, *errors]
    if found["What it now covers"].startswith(NO_CHANGE):
        return []
    if mojo_blocks(found["Newly covered"]) < 2:
        errors.append("`### Newly covered` shows fewer than two ```mojo programs")
    if mojo_blocks(found["Still excluded"]) < 1:
        errors.append("`### Still excluded` shows no ```mojo program")
    if len(re.findall(r"\d[\d,]*", found["Conformance programs"])) < 2:
        errors.append("`### Conformance programs` gives no count before and after")
    for name, version in sorted(widenings(base, head).items()):
        contains = f"{version}.contains"
        if version not in base["pinned"]:
            errors.append(f"{name} becomes {version}, which the base does not pin")
        theorem = base["pinned"].get(contains, [])
        if not any(
            names_whole(version, stated(contains, e["source"])) for e in theorem
        ):
            errors.append(
                f"the base pins no theorem {contains} whose statement names "
                f"{version}: land it before this PR"
            )
        short = ".".join(contains.split(".")[-3:])
        if short not in found["Only grows"]:
            errors.append(f"`### Only grows` does not name {short}")
    return errors


def main():
    body_file = os.environ.get("PR_BODY_FILE")
    base = os.environ.get("PR_BASE")
    if not body_file or not base:
        sys.exit("PR_BODY_FILE and PR_BASE must name the PR's body and base")
    os.chdir(git("rev-parse", "--show-toplevel").strip())
    with open(body_file) as f:
        body = f.read()
    errors = judge(base_manifest(base) or empty(), head_manifest()[0], body)
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        sys.exit(1)
    print("The PR body shows what its pinned-statement change covers, or it has none")


if __name__ == "__main__":
    main()
