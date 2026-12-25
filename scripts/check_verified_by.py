"""Checks that a PR's body says how the change was verified
(docs/decisions/process-verification.md#verified-by, #289).

Usage: PR_BODY_FILE=FILE check_verified_by.py

`.github/workflows/pr-title.yml` runs it on every PR, through the manual hook
`verified-by`, with the PR's body in a file. The body must have a section
`## Verified by` with one or more lines, each a judge and what it judged:

    - proved: the theorems, by name
    - compiler-checked: the programs that pin the change, and where their
      results were recorded
    - tested: the tests or `#guard`s
    - none: the reason, such as a change to documents only

`none` stands alone. HTML comments do not count, so the section as the
template gives it fails until it is filled in.
"""

import os
import re
import sys

JUDGES = ("proved", "compiler-checked", "tested", "none")
HEADING = re.compile(r"(#+)\s+(.*?)\s*#*\s*")
JUDGED = re.compile(rf"(?:[-*+]\s+)?[*_`]*({'|'.join(JUDGES)})[*_`]*:[*_`]*\s*(.*)")
FORM = (
    "the PR's body needs a section `## Verified by` with a line for each judge "
    "of the change: `proved:`, `compiler-checked:`, `tested:` or `none:`, each "
    "followed by what it judged, or for `none` by the reason "
    "(.github/pull_request_template.md)"
)


def section(body: str) -> list[str] | None:
    """The lines under the heading `Verified by`, up to the next heading of
    its level or above, without HTML comments and code blocks; None with no
    such heading."""
    body = re.sub(r"<!--.*?(?:-->|\Z)", "", body, flags=re.DOTALL)
    found: list[str] | None = None
    level, fenced = 0, False
    for line in body.splitlines():
        if line.lstrip().startswith("```"):
            fenced = not fenced
            continue
        if fenced:
            continue
        if heading := HEADING.fullmatch(line):
            if heading[2].lower() == "verified by" and found is None:
                found, level = [], len(heading[1])
                continue
            if found is not None and len(heading[1]) <= level:
                break
        if found is not None:
            found.append(line.strip())
    return found


def judges(lines: list[str]) -> dict[str, str]:
    """Each judge that the lines name, with the text after it, which may go
    on in the lines below."""
    found: dict[str, str] = {}
    name = None
    for line in lines:
        if match := JUDGED.fullmatch(line):
            name = match[1]
            found[name] = f"{found.get(name, '')} {match[2]}".strip()
        elif name is not None:
            found[name] = f"{found[name]} {line}".strip()
    return found


def errors(body: str) -> list[str]:
    lines = section(body)
    if lines is None or not (found := judges(lines)):
        return [FORM]
    wrong = [
        f"`{name}:` under `Verified by` says nothing after it"
        for name, text in found.items()
        if not re.search(r"\w", text)
    ]
    if "none" in found and len(found) > 1:
        wrong.append("`none:` under `Verified by` stands beside another judge")
    return wrong


def main() -> None:
    file = os.environ.get("PR_BODY_FILE")
    if not file:
        sys.exit("PR_BODY_FILE must name the file with the PR's body")
    with open(file) as f:
        found = errors(f.read())
    for error in found:
        print(f"error: {error}", file=sys.stderr)
    if found:
        sys.exit(1)
    print("The PR's body says how the change was verified")


if __name__ == "__main__":
    main()
