#!/usr/bin/env python3
"""Programs of the suite and the probe sweep that share their setup, so that
a file holds only the statements that differ
(tests/conformance/README.md#programs-that-share-their-setup).

`NAME.cases.json` names a template beside it, or elsewhere in `tests/`, and
lists programs, one to a line: a name, the statements, and the compiler's
recorded result without its empty fields. `assemble` puts the statements
into the template, where

- the lines between `#each` and `#end` are repeated for each statement,
- `$n` is the statement's number, from 0, and
- a line `$body` is the statement, at the indentation of that line.

`expand` writes the programs, each with its result beside it as for any
other program, to a temporary directory that lasts as long as the process.

Usage:
  scripts/conformance_cases.py FILE.cases.json NAME
      Prints the program NAME, to run or to read it by itself.
"""

from __future__ import annotations

import json
import re
import sys
import tempfile
from pathlib import Path

SUFFIX = ".cases.json"
EMPTY = {"stdout": [], "class": None, "diagnostic": None}

_scratch = tempfile.TemporaryDirectory(prefix="conformance-cases-")
EXPANDED = Path(_scratch.name).resolve()
_homes: dict[Path, Path] = {}


def assemble(template: str, statements: list[str]) -> str:
    """The program that the template gives for the statements."""
    if not any(line.strip() == "$body" for line in template.splitlines()):
        raise ValueError("the template has no line $body")
    out: list[str] = []
    block: list[str] | None = None
    for line in template.splitlines():
        if line == "#each":
            block = []
        elif line == "#end" and block is not None:
            for n, statement in enumerate(statements):
                for inner in block:
                    out.extend(_filled(inner, n, statement))
            block = None
        elif block is not None:
            block.append(line)
        else:
            out.append(line)
    if block is not None:
        raise ValueError("the template has an #each with no #end")
    return "\n".join(out) + "\n"


def _filled(line: str, n: int, statement: str) -> list[str]:
    if line.strip() != "$body":
        return [line.replace("$n", str(n))]
    indent = line[: line.index("$")]
    return [indent + s if s else s for s in statement.split("\n")]


def is_cases(path: Path) -> bool:
    return path.name.endswith(SUFFIX) and path.is_file()


def expand(cases: Path, root: Path) -> list[Path]:
    """Writes the programs of a cases file of the directory `root` of
    `tests/`, with their recorded results, and gives their paths."""
    cases = cases.resolve()
    try:
        return _expand(cases, root)
    except (KeyError, OSError, TypeError, ValueError) as e:
        raise ValueError(f"{cases}: {type(e).__name__}: {e}") from e


def _expand(cases: Path, root: Path) -> list[Path]:
    data = json.loads(cases.read_text())
    template = (cases.parent / data["template"]).read_text()
    names = [case["name"] for case in data["cases"]]
    if not names:
        raise ValueError("it lists no program")
    if twice := sorted({n for n in names if names.count(n) > 1}):
        raise ValueError(f"it lists {', '.join(twice)} twice")
    for case in data["cases"]:
        if not re.fullmatch(r"\w+", case["name"]):
            raise ValueError(f"{case['name']!r} is no name for a program")
        texts = case["statements"]
        if not texts or not all(isinstance(s, str) for s in texts):
            raise ValueError(f"{case['name']} has no list of statements")
    out = EXPANDED / root.name / cases.parent.relative_to(root.resolve())
    out.mkdir(parents=True, exist_ok=True)
    programs = []
    for case in data["cases"]:
        program = out / f"{case['name']}.mojo"
        if _homes.setdefault(program, cases) != cases:
            raise ValueError(f"{case['name']} is also in {_homes[program]}")
        if (cases.parent / program.name).exists():
            raise ValueError(f"{case['name']} is also a program of its own")
        _write(program, assemble(template, case["statements"]))
        if "outcome" in case:
            result = {k: v for k, v in case.items() if k not in ("name", "statements")}
            _write(program.with_suffix(".json"), json.dumps(EMPTY | result))
        programs.append(program)
    return programs


def _write(path: Path, text: str) -> None:
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def expand_all(root: Path) -> list[Path]:
    """The programs of every cases file under `root`."""
    return [p for c in sorted(root.rglob(f"*{SUFFIX}")) for p in expand(c, root)]


def store(program: Path, result: dict) -> bool:
    """Writes the recorded result of an expanded program to its cases file;
    False when the program is a file of its own."""
    home = _homes.get(program)
    if home is None:
        return False
    data = json.loads(home.read_text())
    case = next(c for c in data["cases"] if c["name"] == program.stem)
    kept = {k: v for k, v in result.items() if EMPTY.get(k, ...) != v}
    named = {"name": case["name"], "statements": case["statements"]}
    case.clear()
    case.update(named | kept)
    home.write_text(dumps(data))
    return True


def dumps(data: dict) -> str:
    """A cases file, one program to a line."""
    rows = ",\n".join(json.dumps(c, ensure_ascii=False) for c in data["cases"])
    return f'{{"template": {json.dumps(data["template"])}, "cases": [\n{rows}\n]}}\n'


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    cases = Path(argv[0]).resolve()
    for program in expand(cases, cases.parent):
        if program.stem == argv[1]:
            print(program.read_text(), end="")
            return 0
    print(f"{argv[0]} lists no {argv[1]}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
