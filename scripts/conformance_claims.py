#!/usr/bin/env python3
"""Lists the `#guard` tests whose programs the compiler treats differently
after a move of the pin, since their comments say what the compiler does
(docs/decisions/conformance-pin.md#claims-in-the-tests).

It makes a copy of each module of lean/MojoGrimoireTest/ in which every parse
prints its program, runs the copies to collect the programs, and builds and
runs each program with both compilers. For each comment that names the
compiler and stands above a guard with a changed program, it prints the
comment, the guards and both results. It only counts the other changed
guards, whose comments make no claim, by module. The generated tests under
Gen/ make no claim about one program, so it leaves them out.

A claim whose guards parse no program, or that only a program in the comment
shows, is not checked. The script ends with the modules that name the
compiler and parse nothing, which need a look by hand.

Usage:
  scripts/conformance_claims.py --old WRAPPER --new WRAPPER [--jobs N]
      [--keep DIR] [FILE...]

--keep writes each changed program to DIR, named by its module and line.

It needs the built Lean package. A FILE is a module under
lean/MojoGrimoireTest/; with none it takes all of them.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from conformance import load_patterns
from conformance_compiler import Result, build_at, wrapper_problem
from conformance_lists import ROOT

LEAN = ROOT / "lean"
TESTS = LEAN / "MojoGrimoireTest"
PARSERS = ("parse", "parseRaw", "parseSubset")
CALL = re.compile(rf"(?<![\w.'])({'|'.join(PARSERS)})(?![\w'])")
CLAIM = re.compile(r"\b(pin|pinned|compiler|nightly)\b")
TRACE = re.compile(r"@@GUARD (\d+)@@|@@PROGRAM@@\n(.*?)\n@@END@@", re.DOTALL)
POSITION = re.compile(r"(?<=\.mojo):\d+:\d+")
LEAN_TIMEOUT = 900


def traced(source: str) -> str:
    """The module with each call of a parser replaced by one that prints its
    program, and each guard preceded by one that prints its line."""
    lines = source.split("\n")
    opened = next((i for i, x in enumerate(lines) if x.startswith("open ")), None)
    if opened is None:
        return source
    start = opened + 1
    while lines[start].startswith(" "):
        start += 1
    out = ["import MojoGrimoire.Parse.Subset"]
    for number, line in enumerate(lines):
        if number == start:
            out += [
                f"private def traced_{name} (s : String) := dbgTrace "
                f'("@@PROGRAM@@\\n" ++ s ++ "\\n@@END@@") fun _ => '
                f"MojoGrimoire.Parse.{name} s"
                for name in PARSERS
            ]
        if line.startswith("#guard"):
            out.append(f'#guard dbgTrace "@@GUARD {number + 1}@@" fun _ => true')
        if number >= start and not line.lstrip().startswith("--"):
            line = CALL.sub(r"traced_\1", line)
        out.append(line)
    return "\n".join(out)


def programs_in(trace: str) -> list[tuple[int, str]]:
    """The programs that a run printed, each with the line of its guard, or 0
    before the first."""
    found, guard = [], 0
    for line, program in TRACE.findall(trace):
        if line:
            guard = int(line)
        elif (guard, program) not in found:
            found.append((guard, program))
    return found


def run_lean(module: Path) -> str:
    """What the traced copy of a test module prints; ValueError when Lean
    rejects the copy, since its programs would be missing."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    for token in ("GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(token, None)
    env["GIT_CEILING_DIRECTORIES"] = str(LEAN / ".lake" / "packages")
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "Traced.lean"
        copy.write_text(traced(module.read_text()))
        proc = subprocess.run(
            ["lake", "env", "lean", str(copy)],
            cwd=LEAN,
            env=env,
            capture_output=True,
            text=True,
            timeout=LEAN_TIMEOUT,
            check=False,
        )
    if proc.returncode != 0:
        first = next((x for x in proc.stdout.splitlines() if "error" in x), "")
        raise ValueError(f"Lean rejects the traced copy: {first or proc.stderr[-200:]}")
    return proc.stderr + proc.stdout


def claim(source: str, guard: int) -> tuple[str, str]:
    """The nearest comment above the guard at the line, and the guard."""
    lines = source.split("\n")
    end = guard
    while end < len(lines) and lines[end].startswith(" "):
        end += 1
    last = guard - 2
    while last >= 0 and not lines[last].startswith("--"):
        last -= 1
    first = last
    while first > 0 and lines[first - 1].startswith("--"):
        first -= 1
    comment = lines[first : last + 1] if last >= 0 else []
    return "\n".join(comment), "\n".join(lines[guard - 1 : end])


def shown(result: Result) -> str:
    """The result as a comment can claim it: without the stack of a crash and
    the position of an abort in the library, which differ between builds."""
    printed = " ".join(repr(POSITION.sub("", line)) for line in result.stdout)
    detail = result.detail or ""
    if result.outcome == "error":
        detail = detail.split(":")[0]
    elif result.outcome != "rejected":
        detail = ""
    return ": ".join(x for x in (result.outcome, printed, detail) if x)


def collect(modules: list[Path], jobs: int) -> tuple[dict, list[str]]:
    """The programs of the modules, each with the guards that parse it, and
    the modules that could not be traced."""

    def one(module: Path):
        try:
            return module, programs_in(run_lean(module)), None
        except (ValueError, subprocess.TimeoutExpired) as e:
            return module, [], str(e)

    homes: dict[str, list[tuple[Path, int]]] = {}
    broken = []
    with ThreadPoolExecutor(jobs) as pool:
        for module, found, problem in pool.map(one, modules):
            if problem:
                broken.append(f"{module.relative_to(TESTS)}: {problem}")
            for guard, program in found:
                homes.setdefault(program, []).append((module, guard))
    return homes, broken


def report(changed: list[tuple[Path, int, str, str]]) -> None:
    """Prints the changed guards, given with both results, by comment."""
    claims: dict[tuple[Path, str], list[str]] = {}
    others: dict[Path, int] = {}
    for module, guard, before, after in sorted(changed):
        comment, text = claim(module.read_text(), guard) if guard else ("", "")
        if not CLAIM.search(comment):
            others[module] = others.get(module, 0) + 1
            continue
        claims.setdefault((module, comment), []).append(
            f"line {guard}: {text}\n  old: {before}\n  new: {after}"
        )
    for (module, comment), guards in claims.items():
        print(f"\n=== {module.relative_to(ROOT)}\n{comment}")
        print("\n".join(guards))
    print(f"\n{len(claims)} comments that name the compiler have a changed program")
    if others:
        print("Changed under a comment that does not name the compiler:")
    for module, count in others.items():
        print(f"{module.relative_to(ROOT)}: {count}")


def compare(
    old: str, new: str, jobs: int, modules: list[Path], keep: Path | None
) -> int:
    homes, broken = collect(modules, jobs)
    patterns = load_patterns()

    def both(text: str) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "program.mojo"
            path.write_text(text if text.endswith("\n") else text + "\n")
            return [shown(build_at(path, mojo, patterns, ())) for mojo in (old, new)]

    with ThreadPoolExecutor(jobs) as pool:
        results = list(zip(homes, pool.map(both, homes), strict=True))
    changed = []
    for text, (before, after) in results:
        if before == after:
            continue
        for module, guard in homes[text]:
            changed.append((module, guard, before, after))
            if keep:
                name = "_".join(module.relative_to(TESTS).with_suffix("").parts)
                taken = len(list(keep.glob(f"{name}_{guard}_*.mojo")))
                (keep / f"{name}_{guard}_{taken}.mojo").write_text(text + "\n")
    report(changed)
    reached = {module for places in homes.values() for module, _ in places}
    unread = [m for m in modules if m not in reached and CLAIM.search(m.read_text())]
    if unread:
        print("Check by hand, since these name the compiler and parse nothing:")
        print("\n".join(str(m.relative_to(ROOT)) for m in unread))
    print(f"{len(homes)} programs of {len(reached)} modules compared")
    for problem in broken:
        print(f"not traced: {problem}", file=sys.stderr)
    return 1 if broken else 0


def main(argv: list[str]) -> int:
    if len(argv) < 4 or argv[0] != "--old" or argv[2] != "--new":
        print(__doc__, file=sys.stderr)
        return 2
    old, new = (str(Path(a).absolute()) if "/" in a else a for a in (argv[1], argv[3]))
    rest, jobs, keep = argv[4:], 4, None
    if len(rest) > 1 and rest[0] == "--jobs" and rest[1].isdigit():
        jobs, rest = max(1, int(rest[1])), rest[2:]
    if len(rest) > 1 and rest[0] == "--keep":
        keep, rest = Path(rest[1]), rest[2:]
        keep.mkdir(parents=True, exist_ok=True)
    modules = [Path(a).resolve() for a in rest] or [
        m for m in sorted(TESTS.rglob("*.lean")) if "Gen" not in m.parts
    ]
    for module in modules:
        if not (module.is_relative_to(TESTS) and module.is_file()):
            print(f"no test module: {module}", file=sys.stderr)
            return 2
    for mojo in (old, new):
        if why := wrapper_problem(mojo):
            print(why, file=sys.stderr)
            return 2
    return compare(old, new, jobs, modules, keep)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
