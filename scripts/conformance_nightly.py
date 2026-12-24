#!/usr/bin/env python3
"""Runs the conformance suite and the probes of tests/sweep/ on a Mojo nightly
newer than the pin, and reports
what changed, without moving the pin (docs/decisions/conformance-pin.md#the-weekly-run).

Usage:
  scripts/conformance_nightly.py run --mojo WRAPPER --pin PIN --shard I/N
      [--jobs J] [--batch SIZE] [--turn T] --out FILE
      Builds the I-th of N shares of the programs of the suite and of the
      sweep, a probe named `sweep/NAME`, with the compiler
      that WRAPPER runs, at the default level and at -O0, J at a time, 4
      unless --jobs says. It writes to FILE, as JSON, each program whose
      result differs from the one recorded on the pin, whose two levels
      differ, or that gives no result. A program that a ruled compiler bug
      names is also built with PIN, the pinned compiler, at -O0, and its
      two -O0 results are compared in place of its levels.
      Programs that finished on the pin are first built SIZE at a time, 200
      unless --batch says, and one whose recorded result shows again at both
      levels has not changed (scripts/conformance_batch.py). Every other
      program is built by itself, and so is one in 20 of those, others at
      each turn T, the number of the week unless --turn says, to count what
      the batches miss. --batch 0 builds every program by itself.
  scripts/conformance_nightly.py bugs --mojo WRAPPER --pin PIN [--jobs J]
      --out FILE
      Builds the reproducer of each compiler bug with WRAPPER and with PIN,
      at the default level and at -O0, J bugs at a time, 4 unless --jobs
      says. It prints whether each changed, and writes to FILE those whose
      results differ.
  scripts/conformance_nightly.py report --shards N [--link URL] [FILE...]
      --out REPORT
      Merges the files of `run` and `bugs` into a Markdown report for the
      issue of the weekly run, says when fewer than N files reported, and
      ends with a link to URL (scripts/conformance_nightly_report.py). The
      report shows only some of the changes; it prints each one, as JSON.

It records nothing, and it fails only when its arguments are unsound: a
report of changes is no failure, and a file that is unsound counts as one
that did not report.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from pathlib import Path

import conformance_batch
from conformance import SWEEP, load_patterns, name_of, programs, recorded
from conformance_cases import EXPANDED
from conformance_compiler import (
    LEVELS,
    Result,
    build_at,
    level_differences,
    same_first_error,
    wrapper_problem,
)
from conformance_lists import bug_records, ruled_bugs
from conformance_nightly_report import options
from conformance_nightly_report import report as report_files

# Each level at which a reproducer is built: the default and -O0.
BUG_LEVELS = (("default", ()), ("-O0", LEVELS["-O0"]))


def share(items: list, index: int, count: int) -> list:
    """The index-th of count shares of items, every count-th item from it."""
    return items[index::count]


def summary(result: Result) -> dict:
    """What a report shows of a result."""
    return {
        "outcome": result.outcome,
        "stdout": list(result.stdout),
        "class": result.error_class,
        "diagnostic": result.detail,
    }


def compare(
    name: str,
    old: Result | None,
    new: Result,
    at_o0: Result,
    ruled: bool = False,
    pin_o0: Result | None = None,
) -> dict | None:
    """The entry of a program whose result changed, or None. The pin's
    result is compared by outcome, output and class, as the suite compares
    the model's; a new message of the same class is no change, but a new
    first error of a rejection with no class is. A level difference of a
    program that a ruled compiler bug names (`ruled`) is no change, as
    recording excuses it; its result at -O0 is compared with the pin's at
    -O0, `pin_o0`, instead, so that a fix at -O0 shows."""
    entry = {
        "name": name,
        "pin": None if old is None else summary(old),
        "new": summary(new),
    }
    if new.outcome == "error" or at_o0.outcome == "error":
        detail = new.detail if new.outcome == "error" else at_o0.detail
        return entry | {"kind": "no result", "detail": detail}
    levels = level_differences(new, at_o0, "-O0")
    if levels and not ruled:
        return entry | {"kind": "levels differ", "detail": "; ".join(levels)}
    if old is None:
        return entry | {"kind": "unrecorded", "detail": None}
    if not same_result(old, new):
        return entry | {"kind": "result changed", "detail": None}
    if ruled and pin_o0 is not None and not same_run(pin_o0, at_o0):
        return entry | {
            "pin": summary(pin_o0),
            "new": summary(at_o0),
            "kind": "result changed",
            "detail": "at -O0",
        }
    return None


def same_result(old: Result, new: Result) -> bool:
    """Whether a program's result is the one recorded on the pin."""
    if (old.outcome, old.stdout, old.error_class) != (
        new.outcome,
        new.stdout,
        new.error_class,
    ):
        return False
    unclassed = old.outcome == "rejected" and old.error_class is None
    return not unclassed or same_first_error(old.detail, new.detail)


def recorded_with_diagnostic(program: Path) -> Result | None:
    """The recorded result, with its diagnostic, which `recorded` leaves out."""
    old = recorded(program)
    if old is None:
        return None
    detail = json.loads(program.with_suffix(".json").read_text()).get("diagnostic")
    return Result(old.outcome, old.stdout, old.error_class, detail)


def run_program(
    program: Path, mojo: str, pin: str, patterns, ruled: dict
) -> dict | None:
    """compare's entry; a build that raises gives no result rather than
    losing the share."""
    name = label(program)
    try:
        new = build_at(program, mojo, patterns, ())
        at_o0 = build_at(program, mojo, patterns, LEVELS["-O0"])
        pin_o0 = (
            build_at(program, pin, patterns, LEVELS["-O0"]) if name in ruled else None
        )
        old = recorded_with_diagnostic(program)
    except Exception as e:  # noqa: BLE001 - any failure is "no result"
        error = Result("error", (), None, f"{type(e).__name__}: {e}")
        return {"name": name, "pin": None, "new": summary(error)} | {
            "kind": "no result",
            "detail": error.detail,
        }
    return compare(name, old, new, at_o0, name in ruled, pin_o0)


def label(program: Path) -> str:
    """A program's name in the report: its suite name, or `sweep/` and its name
    in the sweep for a probe, expanded from a cases file or not."""
    if any(program.is_relative_to(r) for r in (SWEEP, EXPANDED / SWEEP.name)):
        return f"sweep/{name_of(program, SWEEP)}"
    return name_of(program)


def bug_entries() -> list[tuple[str, str]]:
    """Each compiler bug's decision-log entry, or its record's name, and its
    reproducer."""
    return [
        (bug.get("decision_log") or f"compiler-bugs/{name}", bug["reproducer"])
        for name, bug in bug_records().items()
        if isinstance(bug.get("reproducer"), str)
    ]


def same_run(old: Result, new: Result) -> bool:
    """Whether two runs of a reproducer agree. A failed run, such as one
    whose stack overflows, may stop at another line each time, so two
    failed runs agree when the shorter output starts the longer."""
    if (old.outcome, old.error_class) != (new.outcome, new.error_class):
        return False
    if old.outcome == "failed":
        shorter = min(len(old.stdout), len(new.stdout))
        return old.stdout[:shorter] == new.stdout[:shorter]
    return old.stdout == new.stdout


def run_bug(
    name: str, source: str, mojo: str, pin: str, patterns, scratch: Path
) -> list[dict]:
    """An entry for each level at which the reproducer changed."""
    program = scratch / f"{re.sub(r'[^A-Za-z0-9]+', '_', name)}.mojo"
    program.write_text(source)
    found = []
    for level, flags in BUG_LEVELS:
        old = build_at(program, pin, patterns, flags)
        new = build_at(program, mojo, patterns, flags)
        if same_run(old, new):
            continue
        # Some bugs give another output in each build, as D-0029 does: when
        # two builds on the pin disagree, only the outcome and class count.
        again = build_at(program, pin, patterns, flags)
        if not same_run(old, again) and (old.outcome, old.error_class) == (
            new.outcome,
            new.error_class,
        ):
            continue
        found.append(
            {
                "name": name,
                "pin": summary(old),
                "new": summary(new),
                "kind": "bug",
                "detail": f"at {level}",
            }
        )
    return found


def version_of(mojo: str) -> str:
    try:
        done = subprocess.run(
            [mojo, "--version"], check=False, capture_output=True, text=True, timeout=60
        )
    except (OSError, subprocess.SubprocessError, UnicodeDecodeError):
        return ""
    return done.stdout.strip()


def compilers(opts: dict) -> bool:
    for wrapper in (opts["--mojo"], opts["--pin"]):
        if why := wrapper_problem(wrapper):
            print(why, file=sys.stderr)
            return False
    return True


def write(
    opts: dict, shard: str, count: int, changed: list, bugs: list, **batches: int
) -> None:
    data = {
        "version": version_of(opts["--mojo"]),
        "shard": shard,
        "programs": count,
        **batches,
        "changed": changed,
        "bugs": bugs,
    }
    Path(opts["--out"]).write_text(json.dumps(data, indent=1) + "\n")


def run(args: list[str]) -> int:
    opts = options(
        args,
        ("--mojo", "--pin", "--shard", "--out"),
        ("--jobs", "--batch", "--turn"),
        __doc__ or "",
    )
    if opts is None:
        return 2
    shard = re.fullmatch(r"(\d+)/(\d+)", opts["--shard"])
    if not shard or not int(shard[1]) < int(shard[2]):
        print(f"--shard must be I/N with I < N, not {opts['--shard']}", file=sys.stderr)
        return 2
    if not compilers(opts):
        return 2
    index, count = int(shard[1]), int(shard[2])
    jobs = int(opts.get("--jobs", "4"))
    patterns = load_patterns()
    ruled = ruled_bugs()
    mine = share(programs() + programs(SWEEP), index, count)
    size = int(opts.get("--batch", conformance_batch.SIZE))
    turn = int(opts.get("--turn", date.today().toordinal() // 7))
    same: set[Path] = set()
    if size:
        old = {p: recorded_with_diagnostic(p) for p in mine if label(p) not in ruled}
        same = conformance_batch.repeated(
            old, opts["--mojo"], ((), LEVELS["-O0"]), jobs, size
        )
    again = conformance_batch.sample(same, turn)
    print(f"{len(same)} programs did not change in a batch", flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        results = pool.map(
            lambda p: run_program(p, opts["--mojo"], opts["--pin"], patterns, ruled),
            [p for p in mine if p not in same or p in again],
        )
        found = [e for e in results if e]
    names = {label(p) for p in again}
    batches = {
        "batched": len(same),
        "sampled": len(again),
        "missed": sum(e["name"] in names for e in found),
    }
    write(opts, f"{index}/{count}", len(mine), found, [], **batches)
    print(f"{len(mine)} programs, {len(found)} changed; {batches}")
    return 0


def bugs(args: list[str]) -> int:
    opts = options(args, ("--mojo", "--pin", "--out"), ("--jobs",), __doc__ or "")
    if opts is None or not compilers(opts):
        return 2
    mojo, pin = opts["--mojo"], opts["--pin"]
    patterns = load_patterns()
    entries = bug_entries()
    found = []
    with (
        tempfile.TemporaryDirectory() as scratch,
        ThreadPoolExecutor(int(opts.get("--jobs", "4"))) as pool,
    ):
        results = pool.map(
            lambda e: run_bug(*e, mojo, pin, patterns, Path(scratch)), entries
        )
        for (name, _), changes in zip(entries, results, strict=True):
            changed = {c["detail"] for c in changes}
            for level, _ in BUG_LEVELS:
                state = "changed" if f"at {level}" in changed else "same"
                print(f"{name} at {level}: {state}", flush=True)
            found += changes
    write(opts, "bugs", 0, [], found)
    print(f"{len(found)} reproducers changed")
    return 0


def report(args: list[str]) -> int:
    return report_files(args, __doc__ or "")


def main(argv: list[str]) -> int:
    commands = {"run": run, "bugs": bugs, "report": report}
    if not argv or argv[0] not in commands:
        print(__doc__, file=sys.stderr)
        return 2
    return commands[argv[0]](argv[1:])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
