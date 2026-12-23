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

A program of several files (#1817) has `files` in place of `statements`, an
object from the path of each file to its text, and needs no template. The
compiler and the model are given its `main.mojo`, or the file that `entry`
names. `at` is the place of the compiler's first error, `FILE:LINE`.

`input` is what a program finds when it runs, and `wrote` what it left
(`conformance_input.py`).

`expand` writes the programs, each with its result beside it as for any
other program, to a temporary directory that lasts as long as the process. A
program of several files has a directory of its own there, so that it finds
its modules and no other program's.

Usage:
  scripts/conformance_cases.py FILE.cases.json NAME [DIRECTORY]
      Prints the program NAME, to run or to read it by itself, each file
      after a line with its path if it has several. With DIRECTORY, writes
      the files of such a program there instead.
"""

from __future__ import annotations

import json
import re
import sys
import tempfile
from pathlib import Path

import check_hidden_chars
import conformance_input

SUFFIX = ".cases.json"
EMPTY = {"stdout": [], "class": None, "diagnostic": None}
SOURCE = ("name", "statements", "files", "entry", "input")

_scratch = tempfile.TemporaryDirectory(prefix="conformance-cases-")
EXPANDED = Path(_scratch.name).resolve()
_homes: dict[Path, Path] = {}
_folders: dict[Path, Path] = {}
ENTRY = "main.mojo"
# A path below the program's directory, with no `..` in it.
FILE = re.compile(r"(?:\w[\w-]*/)*\w[\w-]*\.mojo")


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


def folder(program: Path) -> Path | None:
    """The directory of an expanded program of several files, or None."""
    return _folders.get(program)


def place(program: Path) -> Path:
    """The path that names a program: its own, or, for a program of several
    files, that of its directory with `.mojo` added."""
    home = folder(program)
    return program if home is None else home.with_name(home.name + ".mojo")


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
    template = None
    if "template" in data:
        template = (cases.parent / data["template"]).read_text()
    names = [case["name"] for case in data["cases"]]
    if not names:
        raise ValueError("it lists no program")
    if twice := sorted({n for n in names if names.count(n) > 1}):
        raise ValueError(f"it lists {', '.join(twice)} twice")
    for case in data["cases"]:
        if not re.fullmatch(r"\w+", case["name"]):
            raise ValueError(f"{case['name']!r} is no name for a program")
        _validate(case, template)
    out = EXPANDED / root.name / cases.parent.relative_to(root.resolve())
    out.mkdir(parents=True, exist_ok=True)
    programs = []
    for case in data["cases"]:
        named = out / f"{case['name']}.mojo"
        if _homes.setdefault(named, cases) != cases:
            raise ValueError(f"{case['name']} is also in {_homes[named]}")
        if (cases.parent / named.name).exists():
            raise ValueError(f"{case['name']} is also a program of its own")
        if "files" in case:
            program = _write_files(named.with_suffix(""), case)
        else:
            program = named
            _write(program, assemble(template, case["statements"]))
        if "input" in case:
            _write(conformance_input.input_file(program), json.dumps(case["input"]))
        if "outcome" in case:
            result = {k: v for k, v in case.items() if k not in SOURCE}
            _write(program.with_suffix(".json"), json.dumps(EMPTY | result))
        programs.append(program)
    return programs


def _validate(case: dict, template: str | None) -> None:
    """ValueError unless the case holds the text of one program."""
    if "input" in case:
        conformance_input.Input.from_json(case["input"])
    if "files" not in case:
        texts = case["statements"]
        if not texts or not all(isinstance(s, str) for s in texts):
            raise ValueError(f"{case['name']} has no list of statements")
        if template is None:
            raise ValueError(f"{case['name']} has statements and no template")
        return
    files = case["files"]
    if "statements" in case or not isinstance(files, dict):
        raise ValueError(f"{case['name']} has no object of files")
    if template is not None:
        raise ValueError(f"{case['name']} has files beside a template")
    if case.get("entry", ENTRY) not in files:
        raise ValueError(f"{case['name']} has no file {case.get('entry', ENTRY)}")
    for path, text in files.items():
        if not FILE.fullmatch(path) or not isinstance(text, str):
            raise ValueError(f"{case['name']} has no text for a file {path!r}")


def _write_files(directory: Path, case: dict) -> Path:
    """Writes a program of several files, and gives the file to run."""
    for path, text in case["files"].items():
        file = directory / path
        file.parent.mkdir(parents=True, exist_ok=True)
        _write(file, text)
    program = directory / case.get("entry", ENTRY)
    _folders[program] = directory
    return program


def _write(path: Path, text: str) -> None:
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def expand_all(root: Path) -> list[Path]:
    """The programs of every cases file under `root`."""
    return [p for c in sorted(root.rglob(f"*{SUFFIX}")) for p in expand(c, root)]


def store(program: Path, result: dict) -> bool:
    """Writes the recorded result of an expanded program to its cases file;
    False when the program is a file of its own."""
    named = place(program)
    home = _homes.get(named)
    if home is None:
        return False
    data = json.loads(home.read_text())
    case = next(c for c in data["cases"] if c["name"] == named.stem)
    kept = {k: v for k, v in result.items() if EMPTY.get(k, ...) != v}
    source = {k: case[k] for k in SOURCE if k in case}
    case.clear()
    case.update(source | kept)
    home.write_text(dumps(data))
    return True


# A text file of the repository holds these characters only as escapes.
ESCAPES = {cp: f"\\u{cp:04x}" for cp in check_hidden_chars.HIDDEN}


def dumps(data: dict) -> str:
    """A cases file, one program to a line."""
    rows = ",\n".join(json.dumps(c, ensure_ascii=False) for c in data["cases"])
    rows = rows.translate(ESCAPES)
    template = data.get("template")
    head = "" if template is None else f'"template": {json.dumps(template)}, '
    return f'{{{head}"cases": [\n{rows}\n]}}\n'


def main(argv: list[str]) -> int:
    if len(argv) not in (2, 3):
        print(__doc__, file=sys.stderr)
        return 2
    cases = Path(argv[0]).resolve()
    for program in expand(cases, cases.parent):
        if place(program).stem == argv[1]:
            return _show(program, argv[2:])
    print(f"{argv[0]} lists no {argv[1]}", file=sys.stderr)
    return 2


def _show(program: Path, target: list[str]) -> int:
    """Prints a program, or writes its files to the directory `target`."""
    home = folder(program)
    if home is None:
        if target:
            print(f"{program.stem} is one file; print it instead", file=sys.stderr)
            return 2
        print(program.read_text(), end="")
        return 0
    for file in sorted(home.rglob("*.mojo"), key=lambda f: (f != program, f)):
        path = file.relative_to(home)
        if target:
            out = Path(target[0]) / path
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(file.read_text())
        else:
            print(f"# {path}\n{file.read_text()}", end="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
