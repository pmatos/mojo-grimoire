#!/usr/bin/env python3
"""Records the compiler's first error for each program of tests/parse/, which
the compiler rejects while it parses, and compares the model with it
(docs/decisions/conformance-pin.md#the-move).

The suite never matches a syntax error of the model with a compiler result,
so `#guard` tests pin the model's side of these rejections, and tables in
docs/decisions/conformance-parse-*.md list them. Each `AREA.cases.json` has
the form of scripts/conformance_cases.py, with two more fields: `page`, the
page of its table, and `rows`, which gives the rows, by their first column,
that its programs stand for. The name of a program is the area, the key of
its row, or `prose` for a claim outside the table, and a tag. Its recorded
result is the `line` and the `diagnostic` of the compiler's first error, or
`accepted`. A program of several files has its `files` instead of
`statements`, in a cases file without a `template`, and its result names the
`file` of the error too. `excused` names why the model may differ: an entry of the
decision log, or the issue of a known gap, such as `#1028`.

Usage:
  scripts/conformance_rejections.py record --mojo WRAPPER [--jobs N] [FILE...]
      Builds each program of the files, or of all, writes the result, and
      lists each program whose result has changed.
  scripts/conformance_rejections.py check [--model MODEL]
      Checks that the model reports a syntax error on the recorded line, that
      it runs each accepted program, and that each row of the tables has a
      program. It needs the built model, and not the compiler.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from conformance import MODEL
from conformance_cases import ENTRY, SUFFIX, assemble
from conformance_compiler import TIMEOUT, wrapper_problem
from conformance_lists import DECISION_LOG, ROOT, is_entry

PROGRAMS = ROOT / "tests" / "parse"
PAGES = ROOT / "docs" / "decisions"
RESULT = ("accepted", "file", "line", "diagnostic")
LOCATED = re.compile(r"^(.*\.mojo):(\d+):\d+: error: (.*)$", re.MULTILINE)
# The model names the file when the program imports another.
MODEL_SYNTAX = re.compile(
    r"^syntax error: (?:line |([^\s:]+\.mojo):)(\d+)", re.MULTILINE
)
HEADERS = ("Program", "Argument")
FIELDS = {"template", "page", "rows", "cases"}
KEY = re.compile(r"_(r\d+|prose)_")

# The text of a program, or the texts of its files by their paths.
Program = str | dict[str, str]


def load(files: list[Path]) -> list[dict]:
    """The files' data, each case with its program; ValueError when a file is
    malformed or a name is used twice."""
    loaded = []
    homes: dict[str, Path] = {}
    for path in files:
        try:
            data = json.loads(path.read_text())
        except json.JSONDecodeError as e:
            raise ValueError(f"{path}: {e}") from e
        if wrong := (set(data) | {"template"}) ^ FIELDS:
            raise ValueError(f"{path}: unknown or missing fields {sorted(wrong)}")
        named = data.get("template")
        template = None if named is None else (path.parent / named).read_text()
        for case in data["cases"]:
            name = case["name"]
            if name in homes:
                raise ValueError(f"{path}: {name} is also in {homes[name]}")
            homes[name] = path
            if ("files" in case) != (template is None):
                raise ValueError(f"{path}: {name} needs a template or files, not both")
            if template is None:
                if ENTRY not in case["files"]:
                    raise ValueError(f"{path}: {name} has no file {ENTRY}")
                case["program"] = case["files"]
                continue
            case["program"] = assemble(template, case["statements"])
            if not all(text in case["program"] for text in case["statements"]):
                raise ValueError(f"{path}: the template drops a statement")
        loaded.append(data)
    return loaded


def dumps(data: dict) -> str:
    """A cases file, with one row of the table and one program to a line."""
    rows = ",\n".join(
        f"{json.dumps(k)}: {json.dumps(v, ensure_ascii=False)}"
        for k, v in data["rows"].items()
    )
    cases = ",\n".join(
        json.dumps({k: v for k, v in c.items() if k != "program"}, ensure_ascii=False)
        for c in data["cases"]
    )
    named = data.get("template")
    template = f'"template": {json.dumps(named)}, ' if named else ""
    return (
        f"{{{template}"
        f'"page": {json.dumps(data["page"])}, "rows": {{\n{rows}\n}}, '
        f'"cases": [\n{cases}\n]}}\n'
    )


def run(command: list[str], program: Program, timeout: int = TIMEOUT):
    """Runs the command on a file that holds the program, or on the main one
    of its files."""
    files = {"program.mojo": program} if isinstance(program, str) else program
    with tempfile.TemporaryDirectory() as tmp:
        for name, text in files.items():
            path = Path(tmp) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        path = Path(tmp) / ("program.mojo" if isinstance(program, str) else ENTRY)
        return subprocess.run(
            [a if a != "FILE" else str(path) for a in command],
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
            cwd=tmp,
        )


# --- the compiler ---------------------------------------------------------


def compiled(program: Program, mojo: str) -> dict | None:
    """The compiler's result, or None when its build does not end in time, or
    fails with no error that names a line, such as a crash."""
    try:
        build = run([mojo, "build", "FILE", "-o", "program"], program, TIMEOUT * 5)
    except subprocess.TimeoutExpired:
        return None
    if build.returncode == 0:
        return {"accepted": True}
    if m := LOCATED.search(build.stderr):
        result = {"line": int(m.group(2)), "diagnostic": m.group(3).strip()}
        return (
            result if isinstance(program, str) else located(m.group(1), result, program)
        )
    return None


def located(path: str, result: dict, files: dict[str, str]) -> dict | None:
    """The result with the file of the program that the path of the compiler's
    message names, or None when it names another."""
    held = [f for f in files if path == f or path.endswith("/" + f)]
    return {"file": max(held, key=len)} | result if held else None


def shown(result: dict) -> str:
    if not result:
        return "no result"
    if result.get("accepted"):
        return "accepted"
    return f"{place(result)}: {result['diagnostic']}"


def place(result: dict) -> str:
    """The line of an error, and its file when the program has several."""
    line = f"line {result['line']}"
    return f"{result['file']}, {line}" if "file" in result else line


def record(mojo: str, jobs: int, files: list[Path]) -> int:
    total = changed = 0
    broken = []
    for path, data in zip(files, load(files), strict=True):
        with ThreadPoolExecutor(jobs) as pool:
            results = list(
                pool.map(lambda c: compiled(c["program"], mojo), data["cases"])
            )
        for case, result in zip(data["cases"], results, strict=True):
            total += 1
            if result is None:
                broken.append(case["name"])
                continue
            old = {k: case.pop(k) for k in RESULT if k in case}
            if old != result:
                changed += 1
                print(f"{case['name']}: {shown(old)} -> {shown(result)}", flush=True)
            case.update(result)
        path.write_text(dumps(data))
    print(f"{total} programs: {changed} changed, {len(broken)} not recorded")
    for name in broken:
        print(
            f"{name}: the build hangs, or fails with no error at a line",
            file=sys.stderr,
        )
    return 1 if broken else 0


# --- the model and the tables ---------------------------------------------


def case_problem(case: dict, model: Path, log: str) -> str | None:
    """How the model differs from the compiler on the program, or what is
    wrong with its excuse, if anything. An excuse covers a syntax error of
    the model on another line, or of a program that the compiler accepts,
    and no other failure."""
    if not any(k in case for k in RESULT):
        return "no recorded result"
    excuse = case.get("excused")
    if excuse and not (is_entry(excuse, log) or re.fullmatch(r"#\d+", excuse)):
        return f"{excuse} is neither an issue nor an entry of the decision log"
    try:
        proc = run([str(model), "FILE"], case["program"])
    except subprocess.TimeoutExpired:
        return "the model does not end in time"
    m = MODEL_SYNTAX.search(proc.stderr)
    found = {"line": int(m.group(2))} if m else {}
    if m and "files" in case:
        found["file"] = m.group(1)
    agrees = proc.returncode == 0
    if not case.get("accepted"):
        agrees = found == {k: case[k] for k in ("file", "line") if k in case}
    if agrees:
        return f"agrees, so {excuse} excuses it no more" if excuse else None
    if excuse and m:
        return None
    got = f"a syntax error on {place(found)}" if m else f"exit code {proc.returncode}"
    return f"the compiler gives {shown(case)}, the model {got}"


def table_rows(page: str) -> list[str]:
    """The first columns of the tables of a page."""
    rows = [
        re.split(r"(?<!\\) \| ", line[2:])[0]
        for line in page.splitlines()
        if line.startswith("| ")
    ]
    return [r for r in rows if r not in HEADERS]


def row_problems(files: list[dict], pages: dict[str, str]) -> list[str]:
    """The rows with no program, and the rows that the pages do not have."""
    stood_for: dict[str, set[str]] = {name: set() for name in pages}
    problems = []
    for data in files:
        keys = {}
        for case in data["cases"]:
            m = KEY.search(case["name"])
            keys[m.group(1) if m else None] = case["name"]
        for key in keys.keys() - data["rows"].keys() - {"prose"}:
            problems.append(f"{keys[key]}: its file has no row of that key")
        for key, row in data["rows"].items():
            if key in keys:
                stood_for.setdefault(data["page"], set()).add(row)
            else:
                problems.append(f"{data['page']}: {key} has no program")
    for name, rows in stood_for.items():
        listed = table_rows(pages.get(name, ""))
        problems += [f"{name}: no program for {r}" for r in listed if r not in rows]
        problems += [f"{name}: no row {r}" for r in sorted(rows - set(listed))]
    return problems


def check(model: Path, files: list[Path]) -> int:
    loaded = load(files)
    cases = [c for data in loaded for c in data["cases"]]
    log = DECISION_LOG.read_text()
    with ThreadPoolExecutor() as pool:
        found = list(pool.map(lambda c: case_problem(c, model, log), cases))
    problems = [
        f"{c['name']}: {p}" for c, p in zip(cases, found, strict=True) if p is not None
    ]
    pages = {p.name: p.read_text() for p in PAGES.glob("conformance-parse-*.md")}
    problems += row_problems(loaded, pages)
    excused = sum("excused" in c for c in cases)
    print(f"{len(cases)} programs, {excused} excused, {len(problems)} problems")
    print("\n".join(problems), file=sys.stderr, end="\n" if problems else "")
    return 1 if problems else 0


def main(argv: list[str]) -> int:
    try:
        return command(argv)
    except (OSError, ValueError) as e:
        print(e, file=sys.stderr)
        return 2


def command(argv: list[str]) -> int:
    files = sorted(PROGRAMS.glob(f"*{SUFFIX}"))
    if not files:
        raise ValueError(f"no program in {PROGRAMS}")
    match argv:
        case ["record", "--mojo", mojo, *rest]:
            jobs = 4
            if len(rest) > 1 and rest[0] == "--jobs" and rest[1].isdigit():
                jobs, rest = max(1, int(rest[1])), rest[2:]
            chosen = [Path(a).resolve() for a in rest]
            if "/" in mojo:
                mojo = str(Path(mojo).absolute())
            if all(p.name.endswith(SUFFIX) and p.is_file() for p in chosen):
                if why := wrapper_problem(mojo):
                    print(why, file=sys.stderr)
                    return 2
                return record(mojo, jobs, chosen or files)
        case ["check"]:
            return check(MODEL, files)
        case ["check", "--model", model]:
            return check(Path(model).resolve(), files)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
