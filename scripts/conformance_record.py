"""The commands of scripts/conformance.py that run the reference compiler on
the suite: `record`, which writes its results, and `levels`, which compares
its optimization levels (docs/decisions/conformance.md#optimization-levels).
"""

from __future__ import annotations

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from pathlib import Path

import conformance
import conformance_batch
import conformance_cases
from conformance import __doc__ as USAGE
from conformance import jobs_and_programs, load_patterns, name_of, programs, recorded
from conformance_compiler import (
    LEVELS,
    Result,
    across_levels,
    build_at,
    level_differences,
    wrapper_problem,
)
from conformance_lists import ruled_bugs

BATCH = "--batch"


def compiler_args(args: list[str]) -> tuple[str, int, list[Path]]:
    """The wrapper, the number of jobs and the programs that `record` or
    `levels` is given; ValueError when an argument is neither."""
    if len(args) < 2 or args[0] != "--mojo":
        raise ValueError("no --mojo WRAPPER")
    jobs, chosen = jobs_and_programs(args[2:], 4)
    return args[1], jobs, chosen


def with_compiler(command, args: list[str], ruled) -> int:
    """Runs `record` or `levels` once its arguments and the wrapper are
    sound: a sweep or recording that compares nothing must not pass."""
    batch = BATCH in args
    try:
        mojo, jobs, chosen = compiler_args([a for a in args if a != BATCH])
    except ValueError as e:
        print(f"{e}\n{USAGE}", file=sys.stderr)
        return 2
    if why := wrapper_problem(mojo):
        print(why, file=sys.stderr)
        return 2
    ruled = ruled_bugs() if ruled is None else ruled
    return command(mojo, jobs, chosen or programs(), ruled, load_patterns(), batch)


def record(args: list[str], ruled: dict[str, str] | None = None) -> int:
    return with_compiler(recording, args, ruled)


def unchanged(mojo: str, jobs: int, targets: list[Path], ruled, levels) -> set[Path]:
    """The programs that a batch shows to give their recorded result at each
    of the levels, less those that a ruled compiler bug names."""
    old = {p: recorded(p) for p in targets if name_of(p) not in ruled}
    return conformance_batch.repeated(old, mojo, [LEVELS[lv] for lv in levels], jobs)


def recording(mojo, jobs, targets, ruled, patterns, batch) -> int:
    same = unchanged(mojo, jobs, targets, ruled, ("-O3", "-O0")) if batch else set()
    again = conformance_batch.sample(same, date.today().toordinal())
    left = [p for p in targets if p not in same or p in again]
    if batch:
        print(
            f"{len(same)} programs give their recorded result in a batch;"
            f" {len(again)} of them are built by themselves too"
        )
    unclassified, refused, missed = [], [], []

    def both(program: Path) -> tuple[Result, Result]:
        return (
            build_at(program, mojo, patterns, ()),
            build_at(program, mojo, patterns, LEVELS["-O0"]),
        )

    with ThreadPoolExecutor(jobs) as pool:
        results = pool.map(both, left)
        for program, (result, at_o0) in zip(left, results, strict=True):
            name = name_of(program)
            if program in again and recorded(program) != result:
                missed.append(name)
            pairs = (("-O3", result), ("-O0", at_o0))
            broken = [f"{lv}: {r.detail}" for lv, r in pairs if r.outcome == "error"]
            found = broken or level_differences(result, at_o0, "-O0")
            is_gm = program.is_relative_to(conformance.GM)
            if is_gm and result.exit_code != at_o0.exit_code:
                found.append(
                    f"exit: {result.exit_code} at -O3, {at_o0.exit_code} at -O0"
                )
            excused = not broken and not is_gm and name in ruled
            if found and not excused:
                refused.extend(f"{name}: {p}" for p in found)
                print(f"{name}: not recorded")
                continue
            if found:
                print(f"{name}: differs at -O0, a compiler bug ruled in {ruled[name]}")
            save(program, result, is_gm)
            print(f"{name}: {result.outcome}", result.error_class or "")
            if result.outcome == "rejected" and result.error_class is None:
                unclassified.append(f"{name}: {result.detail}")
    if unclassified:
        print("\nDiagnostics with no class; add a pattern to diagnostics.json:")
        print("\n".join(unclassified))
    if refused:
        print(
            "\nNot recorded: a build failed with no compiler error, or the result "
            "differs at -O0 and no ruled compiler bug names the program:",
            file=sys.stderr,
        )
        print("\n".join(refused), file=sys.stderr)
    if missed:
        print(
            "\nA batch gave these programs their recorded result, and a build of "
            f"their own does not: record every program again without {BATCH}:",
            file=sys.stderr,
        )
        print("\n".join(missed), file=sys.stderr)
    return 1 if refused or missed else 0


def save(program: Path, result: Result, is_gm: bool) -> None:
    """Writes a result beside its program, or to its cases file."""
    data = result.to_json(include_exit_code=is_gm)
    if (home := conformance_cases.folder(program)) and result.place:
        data["at"] = result.place.removeprefix(f"{home}/")
    if not conformance_cases.store(program, data):
        program.with_suffix(".json").write_text(json.dumps(data, indent=2) + "\n")


def levels(args: list[str], ruled: dict[str, str] | None = None) -> int:
    return with_compiler(sweep, args, ruled)


def sweep(mojo, jobs, targets, ruled, patterns, batch) -> int:
    same = unchanged(mojo, jobs, targets, ruled, LEVELS) if batch else set()

    def differences_of(program: Path) -> tuple[list[str], list[str]]:
        return ([], []) if program in same else across_levels(program, mojo, patterns)

    with ThreadPoolExecutor(jobs) as pool:
        found = list(pool.map(differences_of, targets))
    counts = {"the same": 0, "differ by a ruled compiler bug": 0, "differ": 0}
    counts["could not be built"] = 0
    problems = []
    for program, (broken, differences) in zip(targets, found, strict=True):
        name = name_of(program)
        if broken:
            counts["could not be built"] += 1
            problems.extend(f"{name}: {d}" for d in broken + differences)
        elif not differences:
            counts["the same"] += 1
        elif name in ruled:
            counts["differ by a ruled compiler bug"] += 1
            print(
                f"{name}: differs between levels, a compiler bug ruled in {ruled[name]}"
            )
            print("\n".join(f"  {d}" for d in differences))
        else:
            counts["differ"] += 1
            problems.extend(f"{name}: {d}" for d in differences)
    summary = ", ".join(f"{v} {k}" for k, v in counts.items())
    print(f"{len(targets)} programs at {', '.join(LEVELS)}: {summary}")
    for p in problems:
        print(p, file=sys.stderr)
    return 1 if problems else 0
