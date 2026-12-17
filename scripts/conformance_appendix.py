#!/usr/bin/env python3
"""Runs the examples of the spec's Appendix A, which shows where the spec and
the compiler differ, to find the entries that a move of the pin or a fix has
made out of date (docs/decisions/conformance-pin.md#the-examples-of-appendix-a).

It runs each example with the model and with the new compiler, at the default
level and at -O0, and lists each on which the two agree. With --old it also
lists each whose result changed between the compilers. Two syntax errors agree
when they name the same line. Read the text of a
listed entry against the results: the script does not read what it claims.

An example that is no whole program needs a companion in
docs/conformance/appendix/: a program that has the example's lines, in order,
and what they need. It is named as the entry, with `.2` after the name for its
second example.

Usage:
  scripts/conformance_appendix.py [--old WRAPPER] --new WRAPPER [--jobs N]
      [--model MODEL] [ENTRY...]

An ENTRY is a file under docs/spec/MojoSpec/Chapters/; with none it takes all
of them. The model must be built. It exits with 1 when an example agrees, or
cannot be compared: it is incomplete, a run timed out, or the compiler ended
without an error of its own, unless the entry says that it crashes.
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

from conformance import MODEL, compare, load_patterns, run_model
from conformance_claims import limited_memory, shown
from conformance_compiler import Result, build_at, wrapper_problem
from conformance_lists import ROOT
from conformance_rejections import case_problem, compiled

ENTRIES = ROOT / "docs" / "spec" / "MojoSpec" / "Chapters"
COMPANIONS = ROOT / "docs" / "conformance" / "appendix"
EXAMPLE = re.compile(r"^```[^\n]*\n(.*?)^```", re.MULTILINE | re.DOTALL)
COMMENT = re.compile(r"(^|\s+)#.*$")
MAIN = re.compile(r"^def main\(", re.MULTILINE)
ELLIPSIS = re.compile(r"\.\.\.(\s+#.*)?$", re.MULTILINE)
UNREADABLE = 3  # the model's exit code for a syntax error
LEVELS = ((), ("-O0",))


class Example(NamedTuple):
    entry: Path
    number: int
    program: str
    companion: bool

    def __str__(self) -> str:
        return f"{self.entry.relative_to(ROOT)}, example {self.number}"


# --- the examples ---------------------------------------------------------


def code_lines(text: str) -> list[str]:
    """The lines of code, without their indentation and comments."""
    lines = (COMMENT.sub("", line).strip() for line in text.splitlines())
    return [line for line in lines if line]


def missing_line(example: str, program: str) -> str | None:
    """The first line of the example that the program lacks, if any. An
    ellipsis in the example stands for any code."""
    rest = iter(code_lines(program))
    for line in code_lines(example):
        start = line.removesuffix("...").rstrip()
        if start and not any(
            x.startswith(start) if start != line else x == line for x in rest
        ):
            return line
    return None


def companion(entry: Path, number: int) -> Path:
    suffix = f".{number}" if number > 1 else ""
    return COMPANIONS / f"{entry.stem}{suffix}.mojo"


def load(entries: list[Path]) -> tuple[list[Example], list[str]]:
    """The examples of the entries that can run, and what is wrong with the
    others."""
    examples, problems = [], []
    for entry in entries:
        for number, text in enumerate(EXAMPLE.findall(entry.read_text()), 1):
            example = Example(entry, number, text, False)
            path = companion(entry, number)
            if path.is_file():
                program = path.read_text()
                if line := missing_line(text, program):
                    problems.append(f"{example}: {path.name} lacks the line {line!r}")
                    continue
                example = example._replace(program=program, companion=True)
            elif not MAIN.search(text) or ELLIPSIS.search(text):
                why = "has an ellipsis" if MAIN.search(text) else "no `main`"
                problems.append(f"{example}: {why}, so it needs {path.name}")
                continue
            examples.append(example)
    return examples, problems


def unused(entries: list[Path]) -> list[str]:
    """The companions of no example."""
    used = {
        companion(entry, number)
        for entry in entries
        for number in range(1, len(EXAMPLE.findall(entry.read_text())) + 1)
    }
    return [
        f"{path.relative_to(ROOT)}: no such example"
        for path in sorted(COMPANIONS.glob("*"))
        if path not in used
    ]


# --- comparing ------------------------------------------------------------


def undeclared(example: Example, result: Result) -> bool:
    """Whether the example fails only because it leaves out a declaration.
    An entry about an unknown name gives the class of that error."""
    return (
        not example.companion
        and result.error_class == "unknownVariable"
        and "`unknownVariable`" not in example.entry.read_text()
    )


def broken(example: Example, ours: Result, theirs: list[Result]) -> str | None:
    """Why the runs say nothing about the example, if they do not. A compiler
    that crashes does, when the entry is about that."""
    if ours.outcome == "error" and ours.exit_code != UNREADABLE:
        return f"the model gave no result: {ours.detail}"
    crashes = "crash" in example.entry.read_text()
    for result in theirs:
        timed_out = (result.detail or "").startswith("timed out")
        if result.outcome == "error" and (timed_out or not crashes):
            return f"the compiler gave no result: {result.detail}"
    return None


def agrees(example: Example, ours: Result, theirs: list[Result], mojo: str, model):
    """Whether the model's result is the compiler's at both levels. An error
    of the compiler that has no class may be a syntax error."""
    unclassed = all(r.outcome == "rejected" and not r.error_class for r in theirs)
    if ours.exit_code == UNREADABLE and unclassed:
        found = compiled(example.program, mojo)
        case = {"program": example.program, **(found or {})}
        return found is not None and case_problem(case, model, "") is None
    return not any(compare(result, ours) for result in theirs)


def results(example: Example, mojos: list[str], model: Path, patterns) -> tuple:
    """The model's result, and each compiler's at each level."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "program.mojo"
        path.write_text(example.program)
        try:
            ours = run_model(path, model)
        except subprocess.TimeoutExpired:
            ours = Result("error", (), None, "timed out: model")
        return ours, [
            [build_at(path, mojo, patterns, level) for level in LEVELS]
            for mojo in mojos
        ]


def described(levels: list[Result]) -> str:
    default, unoptimized = map(shown, levels)
    if default == unoptimized:
        return default
    return f"{default}\n  at -O0: {unoptimized}"


def check(
    new: str, old: str | None, jobs: int, model: Path, entries: list[Path], whole: bool
) -> int:
    examples, problems = load(entries)
    if whole:
        problems += unused(entries)
    mojos = [new] + ([old] if old else [])
    patterns = load_patterns()
    agreeing = changed = 0
    unstable = []
    with limited_memory(), ThreadPoolExecutor(jobs) as pool:
        found = pool.map(lambda e: results(e, mojos, model, patterns), examples)
        for example, (ours, theirs) in zip(examples, found, strict=True):
            if undeclared(example, theirs[0][0]):
                name = companion(example.entry, example.number).name
                problems.append(f"{example}: {theirs[0][0].detail}; it needs {name}")
                continue
            if why := broken(example, ours, [r for rs in theirs for r in rs]):
                problems.append(f"{example}: {why}")
                continue
            now = described(theirs[0])
            before = described(theirs[1]) if old else now
            if agrees(example, ours, theirs[0], new, model):
                agreeing += 1
                print(f"\n=== {example}\nthe model agrees: {now}", flush=True)
            if (
                before != now
                and described(results(example, [old], model, patterns)[1][0]) != before
            ):
                unstable.append(example)
            elif before != now:
                changed += 1
                print(
                    f"\n=== {example}\n  old: {before}\n  new: {now}\n  model: {shown(ours)}",
                    flush=True,
                )
    print(f"\n{len(examples)} examples: the model agrees on {agreeing}", end="")
    print(f", and the compiler changed {changed}" if old else "")
    for example in unstable:
        print(f"{example}: the old compiler's result differs from run to run")
    for problem in problems:
        print(problem, file=sys.stderr)
    return 1 if agreeing or problems else 0


def main(argv: list[str]) -> int:
    options = {"--old": None, "--new": None, "--jobs": "4", "--model": str(MODEL)}
    rest = list(argv)
    while len(rest) > 1 and rest[0] in options:
        options[rest[0]] = rest[1]
        rest = rest[2:]
    if not options["--new"] or not options["--jobs"].isdigit():
        print(__doc__, file=sys.stderr)
        return 2
    everything = sorted(ENTRIES.rglob("*.md"))
    entries = [Path(a).resolve() for a in rest] or everything
    for entry in entries:
        if entry not in everything:
            print(f"no entry of the appendix: {entry}", file=sys.stderr)
            return 2
    mojos = [
        str(Path(m).absolute()) if m and "/" in m else m
        for m in (options["--new"], options["--old"])
    ]
    for mojo in filter(None, mojos):
        if why := wrapper_problem(mojo):
            print(why, file=sys.stderr)
            return 2
    model = Path(options["--model"]).absolute()
    if not model.is_file():
        print(f"no model at {model}: run scripts/build-lean.sh", file=sys.stderr)
        return 2
    jobs = max(1, int(options["--jobs"]))
    return check(mojos[0], mojos[1], jobs, model, entries, not rest)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
