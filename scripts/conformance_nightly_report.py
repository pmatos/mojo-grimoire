"""The report of the weekly run of the suite on the newest nightly (#1503):
scripts/conformance_nightly.py report. It reads the shares' files as data
only, since the compiler that wrote them is not trusted: every string from
a compiler goes into a code block whose fence nothing in it can close, and
the report is cut to fit in one comment. The job's log gets every entry, each
on a line of JSON."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

SHOWN = 200
TEXT = 300
LINES = 12
# GitHub refuses a comment longer than 65,536 characters; count UTF-16
# units, the longer measure for text outside the BMP.
BUDGET = 60_000
VERSIONS = 5
NUMBERS = ("--jobs", "--batch", "--turn")
# What a share says of its batches (scripts/conformance_batch.py).
BATCHES = ("batched", "sampled", "missed")


def options(
    args: list[str], needed: tuple[str, ...], optional: tuple[str, ...], usage: str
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
            print(f"unknown or repeated option {arg}\n{usage}", file=sys.stderr)
            return None
        else:
            opts["*"].append(arg)
    wrong = [o for o in needed if o not in opts] + [
        o for o in NUMBERS if o in opts and not re.fullmatch("[0-9]+", opts[o])
    ]
    if opts.get("--jobs") == "0":
        wrong.append("--jobs")
    if wrong:
        print(f"missing or wrong {' '.join(wrong)}\n{usage}", file=sys.stderr)
        return None
    return opts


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
    if not isinstance(data, dict):
        raise TypeError(f"{path} is not a share's file")
    counts = {"programs": data.get("programs")} | {k: data.get(k, 0) for k in BATCHES}
    if any(type(c) is not int or not 0 <= c <= 1_000_000 for c in counts.values()):
        raise TypeError(f"{path} is not a share's file")
    if not all(isinstance(data.get(k, []), list) for k in ("changed", "bugs")):
        raise TypeError(f"{path} does not list its changes")
    return {
        "version": text(data.get("version"), 80) or "",
        "shard": text(data.get("shard"), 20),
        **counts,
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


def size(lines: list[str]) -> int:
    """The length of the lines, joined, in UTF-16 units."""
    return len("\n".join(lines).encode("utf-16-le")) // 2


def heading(shares: list[dict]) -> list[str]:
    versions = sorted({s["version"] for s in shares})
    if len(versions) > VERSIONS:
        versions = versions[:VERSIONS] + [f"… {len(versions) - VERSIONS} more"]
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


def batches(shares: list[dict]) -> list[str]:
    """What the shares say of the programs that they built together."""
    batched, sampled, missed = (sum(s[k] for s in shares) for k in BATCHES)
    if not batched:
        return []
    said = (
        f"{batched} programs gave the pin's result when built together, and"
        f" {sampled} of them were built by themselves too: {missed} changed there."
    )
    if missed:
        said += (
            " So the batches hide changes: run again with `--batch 0`, which"
            " builds every program by itself."
        )
    return [said, ""]


def render(shares: list[dict], expected: int, link: str | None) -> str:
    count = sum(s["programs"] for s in shares)
    changed = [e for s in shares for e in s["changed"]]
    bugs = [e for s in shares for e in s["bugs"]]
    by_kind = {k: [e for e in changed if e["kind"] == k] for k in KINDS[:4]}
    out = heading(shares)
    out += [
        f"{len(shares)} files reported, on {count} programs.",
        "",
        *batches(shares),
        "| Change | Programs |",
        "| --- | ---: |",
        *(f"| {k} | {len(v)} |" for k, v in by_kind.items()),
        f"| compiler bugs whose reproducer changed | {len(bugs)} |",
        "",
    ]
    if len(shares) != expected:
        out += [
            (
                f"{len(shares)} of {expected} files reported:"
                " the rest gave no result, or a file that could not be read."
            ),
            "",
        ]
    tail = [f"[The run and its data]({link})"] if link else []
    used = size(out + tail)
    sections = [("compiler bugs whose reproducer changed", bugs), *by_kind.items()]
    for title, entries in sections:
        if not entries:
            continue
        section = [f"### {title.capitalize()}", ""]
        lines: list[str] = []
        shown = 0
        for entry in sorted(entries, key=lambda e: e["name"])[:SHOWN]:
            block = entry_block(entry) + [""]
            if used + size(section + lines + block) + 200 > BUDGET:
                break
            lines += block
            shown += 1
        if lines:
            section += fenced(lines[:-1])
        if len(entries) > shown:
            section += ["", f"{len(entries) - shown} more are not shown."]
        section.append("")
        out += section
        used += size(section) + 1
    return "\n".join(out + tail).rstrip() + "\n"


def log_line(entry: dict) -> str:
    """An entry as one line of ASCII for the job's log. GitHub runs a line of a
    log that starts with `::` or holds `##[` as a command, so the line starts
    with a brace and holds no `#`."""
    return json.dumps(entry).replace("#", "\\u0023")


def report(args: list[str], usage: str = __doc__ or "") -> int:
    opts = options(args, ("--shards", "--out"), ("--link",), usage)
    if opts is None:
        return 2
    if not opts["--shards"].isdigit():
        print(f"--shards must be a number\n{usage}", file=sys.stderr)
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
    for share in shares:
        for entry in share["changed"] + share["bugs"]:
            print(log_line(entry))
    Path(opts["--out"]).write_text(render(shares, int(opts["--shards"]), link))
    return 0
