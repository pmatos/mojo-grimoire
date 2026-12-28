"""Fail when a Lean file passed by pre-commit names a generated matcher.

Lean compiles each `match` to a constant such as `checkSimple.match_5`, and
numbers it by its place in the function. A proof that names one breaks when
the function changes, even if it does the same as before
(ADR-2026-12-04-1042).
"""

import re
import sys

MATCHER = re.compile(r"\.match_[0-9]+")


def generated_matchers(path: str) -> list[tuple[int, int, str]]:
    """Return (line, column, name) for each generated matcher named in a file."""
    with open(path, encoding="utf-8", errors="replace") as f:
        return [
            (line_no, found.start() + 1, found.group())
            for line_no, line in enumerate(f, start=1)
            for found in MATCHER.finditer(line)
        ]


def main(paths: list[str]) -> int:
    failed = False
    for path in paths:
        for line_no, col, name in generated_matchers(path):
            failed = True
            print(
                f"{path}:{line_no}:{col}: `{name}` is a matcher that Lean generates",
                file=sys.stderr,
            )
    if failed:
        print(
            "\nState what the function does as a lemma next to it, and use that"
            " lemma instead\n(ADR-2026-12-04-1042).",
            file=sys.stderr,
        )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
