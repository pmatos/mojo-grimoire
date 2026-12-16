#!/usr/bin/env python3
"""Records the compiler's first error for each program of tests/parse/, which
the compiler rejects while it parses, and compares the model with it
(docs/decisions/conformance-pin.md#the-move).

The suite never matches a syntax error of the model with a compiler result,
so a `#guard` pins the model's side of each of these programs, and tables in
docs/decisions/conformance-parse-*.md list them. Each `AREA.cases.json` has
the form of scripts/conformance_cases.py, with two more fields: `page`, the
page of its table, and `rows`, which gives the rows, by their first column,
that its programs stand for. The name of a program is the area, the key of
its row, or `prose` for a claim outside the table, and a tag. Its recorded
result is the `line` and the `diagnostic` of the compiler's first error, or
`accepted`. `ruled` names the entry of the decision log that excuses the
model.

Usage:
  scripts/conformance_rejections.py record --mojo WRAPPER [--jobs N] [FILE...]
      Builds each program of the files, or of all, writes the result, and
      lists each program whose result has changed.
  scripts/conformance_rejections.py check [--model MODEL]
      Checks that the model reports a syntax error on the recorded line, that
      it reads each accepted program, and that each row of the tables has a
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
from conformance_cases import SUFFIX, assemble
from conformance_compiler import TIMEOUT, wrapper_problem
from conformance_lists import DECISION_LOG, ROOT, is_entry

PROGRAMS = ROOT / "tests" / "parse"
PAGES = ROOT / "docs" / "decisions"
RESULT = ("accepted", "line", "diagnostic")
LOCATED = re.compile(r"^.*\.mojo:(\d+):\d+: error: (.*)$", re.MULTILINE)
MODEL_SYNTAX = re.compile(r"^syntax error: line (\d+)", re.MULTILINE)
HEADERS = ("Program", "Argument")


def load(path: Path) -> dict:
    data = json.loads(path.read_text())
    template = (path.parent / data["template"]).read_text()
    for case in data["cases"]:
        case["program"] = assemble(template, case["statements"])
        if not all(t in case["program"] for t in case["statements"]):
            raise ValueError(f"{path}: the template drops a statement")
    return data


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
    return (
        f'{{"template": {json.dumps(data["template"])}, '
        f'"page": {json.dumps(data["page"])}, "rows": {{\n{rows}\n}}, '
        f'"cases": [\n{cases}\n]}}\n'
    )


def run(command: list[str], program: str, timeout: int = TIMEOUT):
    """Runs the command on a file that holds the program."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "program.mojo"
        path.write_text(program)
        return subprocess.run(
            [a if a != "FILE" else str(path) for a in command],
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
            cwd=tmp,
        )


# --- the compiler ---------------------------------------------------------


def compiled(program: str, mojo: str) -> dict | None:
    """The compiler's result, or None when its build fails with no error that
    names a line, such as a crash."""
    build = run([mojo, "build", "FILE", "-o", "program"], program, TIMEOUT * 5)
    if build.returncode == 0:
        return {"accepted": True}
    if m := LOCATED.search(build.stderr):
        return {"line": int(m.group(1)), "diagnostic": m.group(2).strip()}
    return None


def shown(result: dict) -> str:
    if not result:
        return "no result"
    if result.get("accepted"):
        return "accepted"
    return f"line {result['line']}: {result['diagnostic']}"


def record(mojo: str, jobs: int, files: list[Path]) -> int:
    changed, broken = [], []
    total = 0
    for path in files:
        data = load(path)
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
                changed.append(f"{case['name']}: {shown(old)} -> {shown(result)}")
            case.update(result)
        path.write_text(dumps(data))
    print("\n".join(changed))
    print(f"{total} programs: {len(changed)} changed, {len(broken)} not recorded")
    for name in broken:
        print(f"{name}: the build fails with no error at a line", file=sys.stderr)
    return 1 if broken else 0


# --- the model and the tables ---------------------------------------------


def model_problem(case: dict, model: Path) -> str | None:
    """How the model differs from the compiler on the program, if it does."""
    if not any(k in case for k in RESULT):
        return "no recorded result"
    proc = run([str(model), "FILE"], case["program"])
    m = MODEL_SYNTAX.search(proc.stderr)
    got = f"a syntax error on line {m.group(1)}" if m else "no syntax error"
    want = "no syntax error"
    if not case.get("accepted"):
        want = f"a syntax error on line {case['line']}"
    return None if got == want else f"the compiler gives {want}, the model {got}"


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
        for key, row in data["rows"].items():
            if any(f"_{key}_" in c["name"] for c in data["cases"]):
                stood_for.setdefault(data["page"], set()).add(row)
            else:
                problems.append(f"{data['page']}: {key} has no program")
    for name, rows in stood_for.items():
        listed = table_rows(pages.get(name, ""))
        problems += [f"{name}: no program for {r}" for r in listed if r not in rows]
        problems += [f"{name}: no row {r}" for r in sorted(rows - set(listed))]
    return problems


def check(model: Path, files: list[Path]) -> int:
    loaded = [load(path) for path in files]
    cases = [c for data in loaded for c in data["cases"]]
    with ThreadPoolExecutor() as pool:
        found = list(pool.map(lambda c: model_problem(c, model), cases))
    log = DECISION_LOG.read_text()
    problems = []
    for case, problem in zip(cases, found, strict=True):
        ruled = case.get("ruled")
        if ruled and not is_entry(ruled, log):
            problems.append(f"{case['name']}: {ruled} is not an entry of the log")
        elif ruled and not problem:
            problems.append(f"{case['name']}: agrees, so {ruled} excuses it no more")
        elif problem and not ruled:
            problems.append(f"{case['name']}: {problem}")
    pages = {p.name: p.read_text() for p in PAGES.glob("conformance-parse-*.md")}
    problems += row_problems(loaded, pages)
    ruled = sum("ruled" in c for c in cases)
    print(f"{len(cases)} programs, {ruled} ruled, {len(problems)} problems")
    print("\n".join(problems), file=sys.stderr, end="\n" if problems else "")
    return 1 if problems else 0


def main(argv: list[str]) -> int:
    files = sorted(PROGRAMS.glob(f"*{SUFFIX}"))
    match argv:
        case ["record", "--mojo", mojo, *rest]:
            jobs = 4
            if len(rest) > 1 and rest[0] == "--jobs" and rest[1].isdigit():
                jobs, rest = max(1, int(rest[1])), rest[2:]
            chosen = [Path(a).resolve() for a in rest]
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
