#!/usr/bin/env python3
"""Runs the conformance suite of tests/conformance/ against the model, and
records the reference compiler's results (docs/decisions/conformance.md).

Each program `tests/conformance/AREA/NAME.mojo` has its expected result in
`AREA/NAME.json`, recorded from the pinned compiler:

    {"outcome": "finished" | "rejected" | "failed",
     "stdout": [the lines printed],
     "class": the class of error of a rejection, or null,
     "diagnostic": the compiler's first error, for a rejection}

A rejection's class is found by matching the compiler's first error against
the patterns of tests/conformance/diagnostics-TOPIC.json, then those of
tests/conformance/diagnostics.json, in order; a diagnostic
that none matches is recorded with the class null, and `record` lists it, so
that a pattern is added for it. When the first error only says that a
function could not be instantiated, the note that names the constraint
which failed is added to it, since that note says why.

Usage:
  scripts/conformance.py record --mojo WRAPPER [--jobs N] [--batch] [PROGRAM...]
      Runs each program, or the whole suite, with the compiler, through the
      wrapper that scripts/install-mojo.sh prints, and writes its expected
      result: a program the compiler cannot build is rejected; one it builds
      is run, and finishes or fails by its exit status. It is also built at
      -O0, and is not recorded when its result there differs from the
      default -O3 build's, unless a ruled compiler bug names it: known.json,
      or a bug's suite_programs in docs/conformance/compiler-bugs/,
      lists it under an entry of the decision log. The recorded result is
      the default build's. It builds 4 programs at a time unless --jobs says.
      With --batch, for a move of the pin, a program whose recorded result
      shows again when many are built together keeps it
      (docs/decisions/conformance-pin.md#programs-built-together).
  scripts/conformance.py levels --mojo WRAPPER [--jobs N] [--batch] [PROGRAM...]
      Builds each program, or the whole suite, at -O0, -O1, -O2 and -O3 and
      with -D ASSERT=all, 4 programs at a time unless --jobs says, and
      lists every program whose result differs between them. It fails when
      a program that no ruled compiler bug names differs. Run it whenever
      the pinned compiler moves. --batch is as for `record`.
  A PROGRAM may also be a NAME.cases.json, for every program it lists
  (scripts/conformance_cases.py), or a directory of the suite or the sweep.
  Both first check that the wrapper builds and runs a trivial program, and
  that each PROGRAM is a file; a build that fails with no error from the
  compiler, or that times out, is never recorded and fails the sweep.
  scripts/conformance.py check [--allow-unrecorded] [--no-build]
      Builds lean/ with scripts/build-lean.sh, unless --no-build, then runs
      the model's executable on every program, 8 at a time, and compares its
      outcome, printed lines and class of error with the expected result. A
      program listed in tests/conformance/known.json disagrees by a decision-log
      entry, which must exist, and one in behind.json since the pin moved
      (scripts/conformance_lists.py). A program with no expected result fails
      unless --allow-unrecorded is given; then the model must still read
      the program and run it without getting stuck.
  scripts/conformance.py gm [--no-build]
      Builds the model unless --no-build and reports agreement on tests/gm/,
      including exit codes. Record its programs with explicit paths, as
      described in tests/gm/README.md. No known disagreements are excused.
  scripts/conformance.py differ --mojo WRAPPER --seed S --count N [...]
      Runs generated programs through the model and the compiler, and
      shrinks every disagreement (scripts/conformance_differ.py).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path

import conformance_cases
import conformance_input
from conformance_compiler import (
    TIMEOUT,
    Result,
    lines,
)
from conformance_lists import (
    DECISION_LOG,
    ROOT,
    SUITE,
    Excuses,
    load_behind,
    load_known,
    ruled_bugs,
)
from junit_report import Report

SWEEP = ROOT / "tests" / "sweep"
PARSE = ROOT / "tests" / "parse"
GM = ROOT / "tests" / "gm"
MODEL = ROOT / "lean" / ".lake" / "build" / "bin" / "mojo-grimoire"
CHECK_JOBS = 8  # how many programs `check` runs at once


def programs(root: Path = SUITE) -> list[Path]:
    """The suite's programs, sorted, then those that share their setup."""
    return sorted(root.rglob("*.mojo")) + conformance_cases.expand_all(root)


def name_of(program: Path, root: Path = SUITE) -> str:
    """A program's name: its path in the suite, without `.mojo`, or its own
    path when it is outside the suite."""
    expanded = conformance_cases.EXPANDED
    program = conformance_cases.place(program)
    for base in (root, expanded / root.name, expanded):
        if program.is_relative_to(base):
            return program.relative_to(base).with_suffix("").as_posix()
    return program.with_suffix("").as_posix()


# --- the model ------------------------------------------------------------

MODEL_REJECTED = re.compile(r"^rejected: (\w+) in (.*)$", re.MULTILINE)
MODEL_FAILED = re.compile(r"^run-time error: (.+)$", re.MULTILINE)


def model_result(code: int, stdout: str, stderr: str) -> Result:
    """The result of a run of the model's executable, from its exit code and
    output (MojoGrimoire.Driver)."""
    if code == 0:
        return Result("finished", lines(stdout), exit_code=code)
    if code == 1 and (m := MODEL_REJECTED.search(stderr)):
        where = f"in {m.group(2)}" if m.group(2) else None
        return Result("rejected", (), m.group(1), where, code)
    if code == 2 and (m := MODEL_FAILED.search(stderr)):
        return Result("failed", lines(stdout), None, m.group(1), code)
    return Result("error", lines(stdout), None, stderr.strip() or f"exit {code}", code)


def run_model(
    program: Path, model: Path = MODEL, *, keep_rejected_output: bool = False
) -> Result:
    given = conformance_input.input_of(program)
    proc, wrote = conformance_input.run_on_model(model, program, given, TIMEOUT)
    result = model_result(proc.returncode, proc.stdout, proc.stderr)
    if result.outcome in ("finished", "failed"):
        result = replace(result, wrote=wrote)
    if keep_rejected_output and result.outcome == "rejected":
        return replace(result, stdout=lines(proc.stdout))
    return result


# --- comparison -----------------------------------------------------------


def compare(expected: Result, actual: Result) -> list[str]:
    """How the model's result differs from the expected one; empty when they
    agree. Lines printed before a run-time failure count; its class does
    not, since the compiler does not name one."""
    if found := runs_cleanly(actual):
        return found
    if expected.outcome != actual.outcome:
        return [f"outcome: expected {expected.outcome}, model {actual.outcome}"]
    problems = []
    if expected.stdout != actual.stdout:
        problems.append(
            f"output: expected {list(expected.stdout)}, model {list(actual.stdout)}"
        )
    if expected.wrote != actual.wrote:
        problems.append(
            f"files: expected {dict(expected.wrote)}, model {dict(actual.wrote)}"
        )
    if expected.outcome == "rejected":
        if expected.error_class is None:
            problems.append("the compiler's diagnostic has no class")
        elif expected.error_class != actual.error_class:
            problems.append(
                f"class: expected {expected.error_class}, model {actual.error_class}"
            )
    return problems


def runs_cleanly(actual: Result) -> list[str]:
    """What is wrong with an unrecorded program's run by the model."""
    if actual.outcome == "error":
        return [f"the model could not run it: {actual.detail}"]
    if actual.outcome == "failed" and (actual.detail or "").startswith("stuck"):
        return [f"the model got stuck: {actual.detail}"]
    return []


def comparable(expected: Result, actual: Result) -> bool:
    """Whether behind.json may excuse the disagreement: the compiler's
    diagnostic, if any, has a class, and the model ran the program, or
    exited with 3 because it does not read it yet."""
    unclassed = expected.outcome == "rejected" and expected.error_class is None
    return not unclassed and (actual.exit_code == 3 or not runs_cleanly(actual))


def recorded(program: Path) -> Result | None:
    """The compiler's result recorded beside a program, or None."""
    expected_file = program.with_suffix(".json")
    if not expected_file.exists():
        return None
    return Result.from_json(json.loads(expected_file.read_text()))


def load_patterns(path: Path = SUITE / "diagnostics.json") -> list[tuple[str, str]]:
    """The patterns, first those of the files `diagnostics-TOPIC.json` beside
    `path`, which match whole messages, then its own."""
    topics = sorted(path.parent.glob(f"{path.stem}-*.json"))
    return [
        (entry["pattern"], entry["class"])
        for file in (*topics, path)
        for entry in json.loads(file.read_text())["patterns"]
    ]


# --- commands -------------------------------------------------------------


def root_of(path: Path) -> Path | None:
    """The suite or the sweep, whichever holds the path."""
    return next((r for r in (SUITE, SWEEP) if path.is_relative_to(r)), None)


def jobs_and_programs(rest: list[str], jobs: int) -> tuple[int, list[Path]]:
    """The number of jobs, `jobs` unless --jobs N is given, and the programs
    named in `rest`; ValueError when an argument is neither."""
    chosen = []
    rest = list(rest)
    while rest:
        arg = rest.pop(0)
        path = Path(arg).resolve()
        if arg == "--jobs" and rest and rest[0].isdigit():
            jobs = max(1, int(rest.pop(0)))
        elif arg.endswith(".mojo") and Path(arg).is_file():
            chosen.append(path)
        elif path.is_dir() and (root := root_of(path)):
            chosen.extend(sorted(path.rglob("*.mojo")))
            for cases in sorted(path.rglob(f"*{conformance_cases.SUFFIX}")):
                chosen.extend(conformance_cases.expand(cases, root))
        elif path.is_relative_to(PARSE):
            raise ValueError(f"scripts/conformance_rejections.py records {arg}")
        elif conformance_cases.is_cases(path):
            root = root_of(path) or path.parent
            chosen.extend(conformance_cases.expand(path, root))
        else:
            raise ValueError(f"neither a program nor an option: {arg}")
    return jobs, chosen


def record(args: list[str], ruled: dict[str, str] | None = None) -> int:
    from conformance_record import record

    return record(args, ruled)


def levels(args: list[str], ruled: dict[str, str] | None = None) -> int:
    from conformance_record import levels

    return levels(args, ruled)


def build_model(args: list[str]) -> int:
    if "--no-build" in args:
        return 0
    return subprocess.run(
        [str(ROOT / "scripts" / "build-lean.sh")], check=False
    ).returncode


def gm_problems(program: Path) -> list[str]:
    """Compare the same observations as the suite, plus the raw status."""
    try:
        if not program.is_file():
            return ["missing source"]
        expected = recorded(program)
        if expected is None:
            return ["no expected result is recorded"]
        if type(expected.exit_code) is not int:
            return ["no exit code is recorded"]
        actual = run_model(program, keep_rejected_output=True)
    except (OSError, TypeError, ValueError, subprocess.TimeoutExpired) as e:
        return [str(e)]
    found = compare(expected, actual)
    if expected.exit_code != actual.exit_code:
        found.append(f"exit: expected {expected.exit_code}, model {actual.exit_code}")
    return found


def gm(args: list[str]) -> int:
    """Report the full GM set. Every program counts, including unread ones."""
    if args and args != ["--no-build"]:
        print("usage: scripts/conformance.py gm [--no-build]", file=sys.stderr)
        return 2
    targets = sorted(
        set(programs(GM)).union(p.with_suffix(".mojo") for p in GM.rglob("*.json"))
    )
    if not targets:
        print("No GM programs found.", file=sys.stderr)
        return 2
    if status := build_model(args):
        return status
    agree = 0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for program, found in zip(targets, pool.map(gm_problems, targets)):
            if found:
                print(f"{name_of(program, GM)}: {', '.join(found)}", file=sys.stderr)
            else:
                agree += 1
    print(f"GM: {agree}/{len(targets)} agree, {len(targets) - agree} disagree")
    return int(agree != len(targets))


def check(args: list[str]) -> int:
    directory = os.environ.pop("JUNIT_DIR", "")
    allow_unrecorded = "--allow-unrecorded" in args
    if status := build_model(args):
        return status
    progs = programs()
    excuses = Excuses(load_behind(), load_known())
    names = {name_of(p) for p in progs}
    problems = excuses.problems(names, DECISION_LOG.read_text())
    counts = {"agree": 0, "known": 0, "behind": 0, "unrecorded": 0, "disagree": 0}
    report = Report("conformance")

    def timed(program: Path) -> tuple[Result, float]:
        start = time.monotonic()
        actual = run_model(program)
        return actual, time.monotonic() - start

    with ThreadPoolExecutor(CHECK_JOBS) as pool:
        results = list(pool.map(timed, progs))
    for program, (actual, seconds) in zip(progs, results, strict=True):
        start = time.monotonic() - seconds
        name = name_of(program)
        expected = recorded(program)
        if expected is None:
            counts["unrecorded"] += 1
            found = runs_cleanly(actual)
            if not allow_unrecorded:
                found = ["no expected result is recorded", *found]
        else:
            judged = excuses.judge(
                name, compare(expected, actual), comparable(expected, actual)
            )
            if judged.excused:
                counts[judged.state] += 1
                report.add("conformance", name, start, "skipped")
                print(f"{name}: {judged.lines[0]}")
                continue
            found = judged.lines
            if not found:
                counts["agree"] += 1
        report.add("conformance", name, start, "failure" if found else "")
        if found:
            counts["disagree"] += 1
            problems.extend(f"{name}: {p}" for p in found)
    summary = ", ".join(f"{v} {k}" for k, v in counts.items())
    report.write(directory)
    print(f"{len(progs)} programs: {summary}")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        subprocess.run(
            [
                sys.executable,
                "-I",
                str(ROOT / "scripts" / "suite_summary.py"),
                "counts",
                "Conformance suite",
                *(f"{k}={v}" for k, v in counts.items()),
            ],
            check=False,
        )
    for p in problems:
        print(p, file=sys.stderr)
    return 1 if problems else 0


def main(argv: list[str]) -> int:
    if argv and argv[0] == "record":
        return record(argv[1:])
    if argv and argv[0] == "check":
        return check(argv[1:])
    if argv and argv[0] == "gm":
        return gm(argv[1:])
    if argv and argv[0] == "levels":
        return levels(argv[1:])
    if argv and argv[0] == "differ":
        from conformance_differ import differ

        return differ(argv[1:], MODEL, ruled_bugs(), load_patterns(), compare, SUITE)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
