#!/usr/bin/env python3
"""Runs the conformance suite on a Mojo nightly newer than the pin, and reports
what changed, without moving the pin (docs/decisions/conformance-pin.md#the-weekly-run).

Usage:
  scripts/conformance_nightly.py run --mojo WRAPPER --pin PIN --shard I/N
      [--jobs J] --out FILE
      Builds the I-th of N shares of the suite's programs with the compiler
      that WRAPPER runs, at the default level and at -O0, J at a time, 4
      unless --jobs says. It writes to FILE, as JSON, each program whose
      result differs from the one recorded on the pin, whose two levels
      differ, or that gives no result. Share 0 also builds the reproducer
      of each compiler bug with WRAPPER and with PIN, the pinned compiler,
      and lists those whose results differ.
  scripts/conformance_nightly.py report --shards N [--link URL] [FILE...]
      --out REPORT
      Merges the shares' files into a Markdown report for the issue of the
      weekly run, says when fewer than N shares reported, and ends with a
      link to URL. It reads each file as data only: every string from a
      compiler goes into a code block, and the report is cut to fit in one
      comment.

It records nothing, and it fails only when its arguments are unsound: a
report of changes is no failure, and a share whose file is unsound counts
as one that did not report.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from conformance import load_patterns, name_of, programs, recorded
from conformance_compiler import (
    LEVELS,
    Result,
    build_at,
    level_differences,
    wrapper_problem,
)
from conformance_lists import COMPILER_BUGS, ruled_bugs

SHOWN = 200
TEXT = 300
LINES = 12
# GitHub refuses a comment longer than 65,536 characters.
BUDGET = 60_000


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
    name: str, old: Result | None, new: Result, at_o0: Result, ruled: bool = False
) -> dict | None:
    """The entry of a program whose result changed, or None. The pin's
    result is compared by outcome, output and class, as the suite compares
    the model's; a new message of the same class is no change. A level
    difference of a program that a ruled compiler bug names (`ruled`) is
    no change, as recording excuses it."""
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
    if (old.outcome, old.stdout, old.error_class) != (
        new.outcome,
        new.stdout,
        new.error_class,
    ):
        return entry | {"kind": "result changed", "detail": None}
    return None


def run_program(program: Path, mojo: str, patterns, ruled: dict) -> dict | None:
    new = build_at(program, mojo, patterns, ())
    at_o0 = build_at(program, mojo, patterns, LEVELS["-O0"])
    name = name_of(program)
    return compare(name, recorded(program), new, at_o0, name in ruled)


def bug_entries() -> list[tuple[str, str]]:
    """Each compiler bug's decision-log entry, or its record's name, and its
    reproducer."""
    found = []
    index = json.loads(COMPILER_BUGS.read_text())
    for bug in index.get("bugs", []):
        record = json.loads((COMPILER_BUGS.parent / bug["entry"]).read_text())
        if isinstance(record.get("reproducer"), str):
            found.append(
                (bug.get("decision_log") or bug["entry"], record["reproducer"])
            )
    return found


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
) -> dict | None:
    program = scratch / f"{re.sub(r'[^A-Za-z0-9]+', '_', name)}.mojo"
    program.write_text(source)
    old = build_at(program, pin, patterns, ())
    new = build_at(program, mojo, patterns, ())
    if same_run(old, new):
        return None
    # Some bugs give another output in each build, as D-0029 does: when two
    # builds on the pin disagree, only the outcome and the class count.
    again = build_at(program, pin, patterns, ())
    if not same_run(old, again) and (old.outcome, old.error_class) == (
        new.outcome,
        new.error_class,
    ):
        return None
    return {
        "name": name,
        "pin": summary(old),
        "new": summary(new),
        "kind": "bug",
        "detail": None,
    }


def run(args: list[str]) -> int:
    opts = options(args, ("--mojo", "--pin", "--shard", "--out"), ("--jobs",))
    if opts is None:
        return 2
    shard = re.fullmatch(r"(\d+)/(\d+)", opts["--shard"])
    if not shard or not int(shard[1]) < int(shard[2]):
        print(f"--shard must be I/N with I < N, not {opts['--shard']}", file=sys.stderr)
        return 2
    index, count = int(shard[1]), int(shard[2])
    for wrapper in (opts["--mojo"], opts["--pin"]):
        if why := wrapper_problem(wrapper):
            print(why, file=sys.stderr)
            return 2
    jobs = int(opts.get("--jobs", "4"))
    patterns = load_patterns()
    ruled = ruled_bugs()
    mine = share(programs(), index, count)
    with ThreadPoolExecutor(jobs) as pool:
        found = [
            e
            for e in pool.map(
                lambda p: run_program(p, opts["--mojo"], patterns, ruled), mine
            )
            if e
        ]
    bugs = []
    if index == 0:
        with tempfile.TemporaryDirectory() as scratch:
            for name, source in bug_entries():
                entry = run_bug(
                    name, source, opts["--mojo"], opts["--pin"], patterns, Path(scratch)
                )
                bugs += [entry] if entry else []
    version = subprocess.run(
        [opts["--mojo"], "--version"],
        check=False,
        capture_output=True,
        text=True,
        timeout=60,
    ).stdout.strip()
    data = {
        "version": version,
        "shard": f"{index}/{count}",
        "programs": len(mine),
        "changed": found,
        "bugs": bugs,
    }
    Path(opts["--out"]).write_text(json.dumps(data, indent=1) + "\n")
    print(
        f"{len(mine)} programs, {len(found)} changed; {len(bugs)} compiler bugs changed"
    )
    return 0


def options(
    args: list[str], needed: tuple[str, ...], optional: tuple[str, ...]
) -> dict | None:
    """The values of the options `needed` and `optional` in args, or None
    when one is missing, unknown or repeated; the rest are files, under '*'."""
    opts: dict = {"*": []}
    rest = list(args)
    while rest:
        arg = rest.pop(0)
        if arg in needed + optional and rest and arg not in opts:
            opts[arg] = rest.pop(0)
        elif arg.startswith("--"):
            print(f"unknown or repeated option {arg}\n{__doc__}", file=sys.stderr)
            return None
        else:
            opts["*"].append(arg)
    missing = [o for o in needed if o not in opts]
    if (
        missing
        or ("--jobs" in opts and not opts["--jobs"].isdigit())
        or opts.get("--jobs") == "0"
    ):
        print(
            f"missing or wrong {' '.join(missing) or '--jobs'}\n{__doc__}",
            file=sys.stderr,
        )
        return None
    return opts


# --- the report: data from the shares, read as untrusted ---------------------


def text(value, limit: int = TEXT) -> str | None:
    """A string from a share, cut to `limit` characters; None stays None."""
    if value is None:
        return None
    if not isinstance(value, str):
        raise TypeError("a share holds a non-string where text belongs")
    return value if len(value) <= limit else value[:limit] + " …"


def checked_result(value) -> dict | None:
    if value is None:
        return None
    if not isinstance(value, dict) or value.get("outcome") not in (
        "finished",
        "rejected",
        "failed",
        "error",
    ):
        raise TypeError("a share holds a result that is not one")
    out = value.get("stdout")
    if not isinstance(out, list):
        raise TypeError("a share holds a result whose output is not a list")
    return {
        "outcome": value["outcome"],
        "stdout": [text(line) for line in out[:LINES]]
        + ([f"… {len(out) - LINES} more lines"] if len(out) > LINES else []),
        "class": text(value.get("class"), 60),
        "diagnostic": text(value.get("diagnostic")),
    }


KINDS = ("result changed", "levels differ", "no result", "unrecorded", "bug")


def checked_entry(value) -> dict:
    if not isinstance(value, dict) or value.get("kind") not in KINDS:
        raise TypeError("a share holds an entry of no known kind")
    return {
        "name": text(value.get("name"), 160) or "",
        "kind": value["kind"],
        "pin": checked_result(value.get("pin")),
        "new": checked_result(value.get("new")),
        "detail": text(value.get("detail")),
    }


def load_share(path: Path) -> dict:
    data = json.loads(path.read_text())
    count = data.get("programs") if isinstance(data, dict) else None
    if type(count) is not int or not 0 <= count <= 1_000_000:
        raise TypeError(f"{path} is not a share's file")
    if not all(isinstance(data.get(k, []), list) for k in ("changed", "bugs")):
        raise TypeError(f"{path} does not list its changes")
    return {
        "version": text(data.get("version"), 80) or "",
        "shard": text(data.get("shard"), 20),
        "programs": data["programs"],
        "changed": [checked_entry(e) for e in data.get("changed", [])],
        "bugs": [checked_entry(e) for e in data.get("bugs", [])],
    }


def fenced(lines: list[str]) -> list[str]:
    """Lines in a code block whose fence no line can close."""
    longest = max(
        (len(m) for line in lines for m in re.findall(r"`+|~+", line)), default=0
    )
    fence = "~" * max(3, longest + 1)
    return [fence, *lines, fence]


def result_lines(label: str, result: dict | None) -> list[str]:
    if result is None:
        return [f"{label}: not recorded"]
    head = f"{label}: {result['outcome']}"
    if result["class"]:
        head += f" ({result['class']})"
    body = [f"  {line}" for line in result["stdout"]]
    if result["outcome"] in ("rejected", "error") and result["diagnostic"]:
        body.append(f"  {result['diagnostic']}")
    return [head, *body]


def entry_block(entry: dict) -> list[str]:
    lines = [f"{entry['name']}: {entry['kind']}"]
    if entry["detail"]:
        lines.append(f"  {entry['detail']}")
    return lines + result_lines("pin", entry["pin"]) + result_lines("new", entry["new"])


def heading(shares: list[dict]) -> list[str]:
    versions = sorted({s["version"] for s in shares})
    if len(versions) == 1 and re.fullmatch(
        r"Mojo [0-9A-Za-z.]+ \([0-9a-f]+\)", versions[0]
    ):
        return [f"## The suite on `{versions[0]}`", ""]
    if not versions:
        return ["## The suite on the newest nightly", ""]
    return [
        "## The suite on a compiler that reports these versions",
        "",
        *fenced(versions),
        "",
    ]


def render(shares: list[dict], expected: int, link: str | None) -> str:
    count = sum(s["programs"] for s in shares)
    changed = [e for s in shares for e in s["changed"]]
    bugs = [e for s in shares for e in s["bugs"]]
    by_kind = {k: [e for e in changed if e["kind"] == k] for k in KINDS[:4]}
    out = heading(shares)
    out += [
        f"{len(shares)} shares ran {count} programs.",
        "",
        "| Change | Programs |",
        "| --- | ---: |",
        *(f"| {k} | {len(v)} |" for k, v in by_kind.items()),
        f"| compiler bugs whose reproducer changed | {len(bugs)} |",
        "",
    ]
    if len(shares) != expected:
        out += [
            (
                f"{len(shares)} of {expected} shares reported:"
                " the rest gave no result, or a file that could not be read."
            ),
            "",
        ]
    tail = [f"[The run and its data]({link})"] if link else []
    used = len("\n".join(out + tail))
    sections = [("compiler bugs whose reproducer changed", bugs), *by_kind.items()]
    for title, entries in sections:
        if not entries:
            continue
        section = [f"### {title.capitalize()}", ""]
        lines: list[str] = []
        shown = 0
        for entry in sorted(entries, key=lambda e: e["name"])[:SHOWN]:
            block = entry_block(entry) + [""]
            if used + len("\n".join(section + lines + block)) + 200 > BUDGET:
                break
            lines += block
            shown += 1
        if lines:
            section += fenced(lines[:-1])
        if len(entries) > shown:
            section += ["", f"{len(entries) - shown} more are not shown."]
        section.append("")
        out += section
        used += len("\n".join(section)) + 1
    return "\n".join(out + tail).rstrip() + "\n"


def report(args: list[str]) -> int:
    opts = options(args, ("--shards", "--out"), ("--link",))
    if opts is None:
        return 2
    if not opts["--shards"].isdigit():
        print(f"--shards must be a number\n{__doc__}", file=sys.stderr)
        return 2
    shares = []
    for f in opts["*"]:
        try:
            shares.append(load_share(Path(f)))
        except (OSError, ValueError, TypeError, RecursionError) as e:
            print(f"cannot read the share {f}: {e}", file=sys.stderr)
    link = opts.get("--link")
    if link is not None and not re.fullmatch(
        r"https://github\.com/[\w.-]+/[\w.-]+/actions/runs/\d+", link
    ):
        print(f"--link must be the URL of a run, not {link!r}", file=sys.stderr)
        return 2
    Path(opts["--out"]).write_text(render(shares, int(opts["--shards"]), link))
    return 0


def main(argv: list[str]) -> int:
    commands = {"run": run, "report": report}
    if not argv or argv[0] not in commands:
        print(__doc__, file=sys.stderr)
        return 2
    return commands[argv[0]](argv[1:])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
