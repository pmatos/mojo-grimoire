#!/usr/bin/env python3
"""Lists the `#guard` tests whose programs the compiler treats differently
after a move of the pin, since their comments say what the compiler does
(docs/decisions/conformance-pin.md#claims-in-the-tests).

It makes a copy of each module of lean/MojoGrimoireTest/ in which every parse
prints its program, runs the copies to collect the programs, and builds and
runs each program with both compilers at the default level. For each comment
above a guard with a changed program, it prints the comment, the guards and
both results, first the comments that name the compiler. The others state
what Mojo does too, in other words. The generated tests under Gen/ make no
claim about one program, so it leaves them out.

The script ends with the guards of which no program ran, in the modules that
name the compiler. They need a look by hand, and so does a claim about -O0
or about a program that only the comment shows.

Usage:
  scripts/conformance_claims.py --old WRAPPER --new WRAPPER [--jobs N]
      [--keep DIR] [FILE...]

--keep writes each changed program to DIR, named by its module and line.

It needs the Lean package built at this commit. A FILE is a module under
lean/MojoGrimoireTest/; with none it takes all of them.
"""

from __future__ import annotations

import os
import re
import resource
import signal
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path

from conformance import load_patterns
from conformance_compiler import Result, build_at, wrapper_problem
from conformance_lists import ROOT

LEAN = ROOT / "lean"
TESTS = LEAN / "MojoGrimoireTest"
PARSERS = ("parse", "parseRaw", "parseSubset")
CALL = re.compile(
    rf"(?<![\w.'])(?:(?:MojoGrimoire\.)?Parse\.)?({'|'.join(PARSERS)})(?![\w'])"
)
GUARD = re.compile(r"#guard\b")
IMPORT = re.compile(r"^import MojoGrimoireTest\.(\S+)$", re.MULTILINE)
CLAIM = re.compile(r"\b(pin|pinned|compiler|nightly)\b")
TRACE = re.compile(r"@@GUARD (\d+)@@|@@PROGRAM@@\n(.*?)\n@@END@@", re.DOTALL)
POSITION = re.compile(r"(?<=\.mojo):\d+:\d+")
TIMED_OUT = "error: timed out"
LEAN_TIMEOUT = 900
MEMORY = 16 << 30


# --- tracing --------------------------------------------------------------


def code(source: str) -> list[str]:
    """The lines of a module, with each line of a `--` comment empty."""
    return ["" if x.lstrip().startswith("--") else x for x in source.split("\n")]


def traced(source: str) -> str:
    """The module with each call of a parser replaced by one that prints its
    program, and each guard preceded by one that prints its line. It imports
    the traced copies of the test modules that it imports, in which the
    helpers that parse a program print it too."""
    lines = source.split("\n")
    opened = next((i for i, x in enumerate(lines) if x.startswith("open ")), None)
    if opened is None:
        return IMPORT.sub(r"import TracedTest.\1", source)
    start = opened + 1
    while lines[start].startswith(" "):
        start += 1
    out = ["import MojoGrimoire.Parse.Subset"]
    for number, (line, live) in enumerate(zip(lines, code(source), strict=True)):
        if number == start:
            out += [
                f"private def traced_{name} (s : String) := dbgTrace "
                f'("@@PROGRAM@@\\n" ++ s ++ "\\n@@END@@") fun _ => '
                f"MojoGrimoire.Parse.{name} s"
                for name in PARSERS
            ]
        if GUARD.match(line):
            out.append(f'#guard dbgTrace "@@GUARD {number + 1}@@" fun _ => true')
        if number >= start and live:
            line = CALL.sub(r"traced_\1", line)
        out.append(IMPORT.sub(r"import TracedTest.\1", line))
    return "\n".join(out)


def imported(source: str) -> list[Path]:
    """The test modules that a test module imports."""
    return [
        TESTS / (name.replace(".", "/") + ".lean") for name in IMPORT.findall(source)
    ]


def parses(module: Path) -> bool:
    """Whether the module, or a test module that it imports, calls a parser."""
    source = module.read_text()
    calls = "MojoGrimoire.Parse" in source and any(map(CALL.search, code(source)))
    return calls or any(map(parses, imported(source)))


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


def run_lean(module: Path, tree: Path, *output: str) -> str:
    """What the traced copy of a test module prints, written in the
    directory `tree`, which holds the copies that it imports; ValueError when
    Lean rejects it, since its programs would be missing."""
    copy = tree / "TracedTest" / module.relative_to(TESTS)
    copy.parent.mkdir(parents=True, exist_ok=True)
    copy.write_text(traced(module.read_text()))
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    for token in ("GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(token, None)
    env["GIT_CEILING_DIRECTORIES"] = str(LEAN / ".lake" / "packages")
    script = 'LEAN_PATH="$0:$LEAN_PATH" exec lean "$@"'
    command = ["lake", "env", "sh", "-c", script, str(tree), "-R", str(tree)]
    with subprocess.Popen(
        [*command, *output, str(copy)],
        cwd=LEAN,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    ) as proc:
        try:
            out, err = (x.decode() for x in proc.communicate(timeout=LEAN_TIMEOUT))
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            raise ValueError("Lean does not end in time") from None
    if proc.returncode != 0:
        first = next((x for x in out.splitlines() if "error" in x), err[-200:])
        raise ValueError(f"Lean rejects the traced copy: {first[:300]}")
    return err + out


def build_helpers(module: Path, tree: Path) -> None:
    """Builds the traced copy of each test module that the module imports,
    after those that it imports itself."""
    for helper in imported(module.read_text()):
        olean = tree / "TracedTest" / helper.relative_to(TESTS).with_suffix(".olean")
        if not olean.exists():
            build_helpers(helper, tree)
            run_lean(helper, tree, "-o", str(olean))


def collect(
    modules: list[Path], jobs: int
) -> tuple[dict[str, list[tuple[Path, int]]], dict[Path, str]]:
    """The programs of the modules, each with the guards that parse it, and
    why each module that could not be traced failed."""
    homes: dict[str, list[tuple[Path, int]]] = {}
    broken = {}
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        wanted = []
        for module in filter(parses, modules):
            try:
                build_helpers(module, Path(tmp))
                wanted.append(module)
            except ValueError as e:
                broken[module] = f"a module that it imports: {e}"

        def one(module: Path) -> tuple[list[tuple[int, str]], str | None]:
            try:
                return programs_in(run_lean(module, Path(tmp))), None
            except ValueError as e:
                return [], str(e)

        for module, (found, problem) in zip(wanted, pool.map(one, wanted), strict=True):
            if problem:
                broken[module] = problem
            for guard, program in found:
                homes.setdefault(program, []).append((module, guard))
    return homes, broken


# --- comparing ------------------------------------------------------------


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
    elif result.outcome == "failed":
        detail = f"exit {result.exit_code}"
    elif result.outcome != "rejected":
        detail = ""
    return ": ".join(x for x in (result.outcome, printed, detail) if x)


def report(changed: list[tuple[Path, int, str, str]]) -> None:
    """Prints the changed guards, given with both results, by comment, first
    those under a comment that names the compiler."""
    comments: dict[tuple[bool, Path, str], list[str]] = {}
    for module, guard, before, after in sorted(changed):
        comment, text = claim(module.read_text(), guard) if guard else ("", "")
        place = f"line {guard}: {text}" if guard else "before the first guard"
        comments.setdefault((not CLAIM.search(comment), module, comment), []).append(
            f"{place}\n  old: {before}\n  new: {after}"
        )
    for (_, module, comment), guards in sorted(comments.items()):
        print(f"\n=== {module.relative_to(ROOT)}\n{comment}")
        print("\n".join(guards))
    named = sum(not silent for silent, _, _ in comments)
    print(f"\n{len(comments)} comments to check, the first {named} name the compiler")


def by_hand(modules: list[Path], reached: set[tuple[Path, int]]) -> list[str]:
    """The modules that name the compiler and have guards for which no
    program ran in the comparison, with the lines of those guards."""
    out = []
    for module in modules:
        source = module.read_text()
        guards = [n for n, x in enumerate(source.split("\n"), 1) if GUARD.match(x)]
        missed = [str(n) for n in guards if (module, n) not in reached]
        if missed and CLAIM.search(source):
            lines = "all" if len(missed) == len(guards) else ", ".join(missed)
            out.append(f"{module.relative_to(ROOT)}: {lines}")
    return out


@contextmanager
def limited_memory() -> Iterator[None]:
    """Limits the memory of each process started inside. A program may fill
    a list without end, such as List[Int](r) for a range with a step of 0."""
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    limits = [MEMORY] + [x for x in (soft, hard) if x != resource.RLIM_INFINITY]
    resource.setrlimit(resource.RLIMIT_AS, (min(limits), hard))
    try:
        yield
    finally:
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))


def compare(
    old: str, new: str, jobs: int, modules: list[Path], keep: Path | None
) -> int:
    homes, broken = collect(modules, jobs)
    patterns = load_patterns()

    def both(text: str) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "program.mojo"
            path.write_bytes((text if text.endswith("\n") else text + "\n").encode())
            return [shown(build_at(path, mojo, patterns, ())) for mojo in (old, new)]

    with limited_memory(), ThreadPoolExecutor(jobs) as pool:
        results = dict(zip(homes, pool.map(both, homes), strict=True))
    changed, reached = [], set()
    for text, (before, after) in results.items():
        if before == after == TIMED_OUT:
            continue
        reached.update(homes[text])
        if before == after:
            continue
        for module, guard in homes[text]:
            changed.append((module, guard, before, after))
            if keep:
                name = "_".join(module.relative_to(TESTS).with_suffix("").parts)
                taken = len(list(keep.glob(f"{name}_{guard}_*.mojo")))
                (keep / f"{name}_{guard}_{taken}.mojo").write_bytes(text.encode())
    report(changed)
    if unread := by_hand([m for m in modules if m not in broken], reached):
        print("Check by hand the guards on these lines, whose programs did not run:")
        print("\n".join(unread))
    slow = sum(pair == [TIMED_OUT, TIMED_OUT] for pair in results.values())
    print(f"{len(homes)} programs, {slow} of them too slow for both compilers")
    for module, problem in broken.items():
        print(f"not traced: {module.relative_to(ROOT)}: {problem}", file=sys.stderr)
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
        if any(keep.iterdir()):
            print(f"{keep} is not empty", file=sys.stderr)
            return 2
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
