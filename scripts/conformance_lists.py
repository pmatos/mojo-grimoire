#!/usr/bin/env python3
"""The programs of the suite that may disagree with the compiler, and why.

- tests/conformance/known.json lists those of a ruled compiler bug, each with
  its entry of the decision log.
- tests/conformance/behind.json lists those on which the model is behind
  since the last move of the pin, each with the number of its open issue
  (docs/decisions/conformance-pin.md#programs-on-which-the-model-is-behind).
- tests/sweep/behind.json, with a FEATURE/behind.json in any folder of the
  sweep, lists the probes on which the model is behind, each with the number
  of its feature's issue
  (docs/decisions/process-rule-loop.md#the-probe-guard). A folder's own list
  names only probes of that folder, and no probe is in two lists.

Usage:
  scripts/conformance_lists.py
      Compares behind.json with its state at the base commit: $BEHIND_BASE,
      which CI sets to the merge's first parent, or else the merge base of
      origin/main and HEAD, with the merge that is being committed, if any.
      It fails when a program is added and the pin did not move, when the
      pin moves and the base's list is not empty, or when the version changes
      without the rest of the pin. It also fails when the sweep's lists add a
      probe whose recorded result the change does not write.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "tests" / "conformance"
DECISION_LOG = ROOT / "docs" / "conformance" / "decision-log.md"
COMPILER_BUGS = ROOT / "docs" / "conformance" / "compiler-bugs"
BEHIND = "tests/conformance/behind.json"
SWEEP_BEHIND = "tests/sweep/behind.json"
SWEEP_LIST = re.compile(r"^tests/sweep/(?:[^/]+/)?behind\.json$")
INSTALLER = "scripts/install-mojo.sh"
REFERENCE = "lean/MojoGrimoire/Reference.lean"


def load_known(path: Path = SUITE / "known.json") -> dict[str, str]:
    return json.loads(path.read_text())["known"] if path.exists() else {}


def load_behind(path: Path = SUITE / "behind.json") -> dict[str, int]:
    return parse_behind(path.read_text()) if path.exists() else {}


def parse_behind(text: str) -> dict[str, int]:
    match json.loads(text):
        case {"behind": dict(behind)}:
            return behind
    raise ValueError('behind.json needs an object under "behind"')


def sweep_lists(paths: list[str]) -> list[str]:
    """The sweep's lists among `paths`, relative to the repository: the shared
    one and each folder's own."""
    return sorted(p for p in paths if SWEEP_LIST.match(p))


def merge_sweep_lists(texts: dict[str, str]) -> dict[str, int]:
    """The probes that the sweep's lists name, from each list's path and text.
    A folder's list names only probes of its folder, and a probe is in one
    list at most."""
    merged: dict[str, int] = {}
    for path, text in sorted(texts.items()):
        folder = Path(path).parent.relative_to("tests/sweep").as_posix()
        for name, issue in parse_behind(text).items():
            if folder != "." and Path(name).parent.as_posix() != folder:
                raise ValueError(f"{path} lists {name}, which is not in {folder}/")
            if name in merged:
                raise ValueError(f"{path} lists {name}, as another list does")
            merged[name] = issue
    return merged


def load_sweep_behind(root: Path = ROOT) -> dict[str, int]:
    """The probes that the sweep's lists name in the working tree."""
    paths = [
        p.relative_to(root).as_posix() for p in root.glob("tests/sweep/**/behind.json")
    ]
    return merge_sweep_lists({p: (root / p).read_text() for p in sweep_lists(paths)})


def is_entry(entry: str, log: str) -> bool:
    """Whether `entry` is the id of an entry of the decision log."""
    return re.fullmatch(r"D-\d{4}", entry) is not None and f"### {entry}:" in log


@dataclass(frozen=True)
class Judgement:
    """What the lists make of one program: "agree", "known" or "behind",
    whose disagreement a list excuses, or "disagree", which fails the check.
    The lines say why a list excuses it, or what is wrong."""

    state: str
    lines: list[str]

    @property
    def excused(self) -> bool:
        return self.state in ("known", "behind")


@dataclass(frozen=True)
class Excuses:
    """The programs that may disagree with the compiler: those on which the
    model is behind, each with its issue, and those of a ruled compiler bug,
    each with its entry of the decision log. The sweep has none of these."""

    behind: dict[str, int]
    known: dict[str, str] = field(default_factory=dict)

    def problems(self, names: set[str], log: str = "") -> list[str]:
        """Problems with the lists themselves, given the names of the programs
        and the text of the decision log."""
        problems = []
        for name, entry in sorted(self.known.items()):
            if name not in names:
                problems.append(f"known.json lists {name}, which is not a program")
            if not is_entry(entry, log):
                problems.append(f"known.json cites {entry} for {name}, not an entry")
        for name, issue in sorted(self.behind.items()):
            if name not in names:
                problems.append(f"behind.json lists {name}, which is not a program")
            if name in self.known:
                problems.append(f"behind.json lists {name}, as known.json does")
            if type(issue) is not int or issue < 1:
                problems.append(f"behind.json gives {issue!r} for {name}, not an issue")
        return problems

    def judge(self, name: str, found: list[str], comparable: bool = True) -> Judgement:
        """What becomes of a program whose differences from the compiler are
        `found`. A listed program that agrees fails, so that the change that
        fixes it takes it off its list. behind.json excuses a disagreement only
        when the two results are `comparable`."""
        entry, issue = self.known.get(name), self.behind.get(name)
        if found and entry is not None:
            return Judgement("known", [f"known disagreement, {entry}"])
        if found and issue is not None and comparable:
            return Judgement("behind", [f"behind, #{issue}: {'; '.join(found)}"])
        if not found and issue is not None:
            found = [f"agrees, but behind.json lists it under #{issue}; take it off"]
        elif not found and entry is not None:
            found = [f"agrees, but known.json lists it under {entry}; take it off"]
        return Judgement("disagree" if found else "agree", found)


def bug_records(folder: Path = COMPILER_BUGS) -> dict[str, dict]:
    """The records of the compiler bugs, by file name: the folder is the
    list, so that a new bug is a new file and changes no other."""
    return {p.name: json.loads(p.read_text()) for p in sorted(folder.glob("*.json"))}


def ruled_bugs(
    known: Path = SUITE / "known.json",
    bugs: Path = COMPILER_BUGS,
    log: Path = DECISION_LOG,
) -> dict[str, str]:
    """The programs that a ruled compiler bug names, with its entry: those
    that known.json lists, or that a record of compiler-bugs/ lists in
    its suite_programs, under an entry of the decision log. A bug that
    shows only below -O3 names its programs in its record alone,
    since the model agrees with their recorded result. A bug ruled a draft
    only has no entry (`decision_log` null), so it excuses none. Nor does
    behind.json, whose programs are no compiler bug."""
    text = log.read_text()
    named = list(load_known(known).items()) + [
        (name, bug.get("decision_log") or "")
        for bug in bug_records(bugs).values()
        for name in bug.get("suite_programs", [])
    ]
    return {name: entry for name, entry in named if is_entry(entry, text)}


# --- the list against its base --------------------------------------------


@dataclass(frozen=True)
class Pin:
    """What scripts/install-mojo.sh pins: the version, the line with which
    the compiler reports it, and the sha256 of each wheel."""

    version: str
    line: str
    hashes: tuple[str, ...]


def read_pin(installer: str) -> Pin:
    """The pin of the text of scripts/install-mojo.sh."""
    found = []
    for name in ("version", "version_line"):
        values = re.findall(rf'^readonly {name}="([^"]+)"$', installer, re.MULTILINE)
        if len(values) != 1:
            raise ValueError(f"{INSTALLER} sets {name} {len(values)} times, not once")
        found.append(values[0])
    hashes = re.findall(r'\.whl ([0-9a-f]{64})"$', installer, re.MULTILINE)
    wheels = [line for line in installer.splitlines() if ".whl " in line]
    if not hashes or len(hashes) != len(wheels):
        raise ValueError(f"{INSTALLER}: {len(hashes)} sha256 for {len(wheels)} wheels")
    return Pin(*found, tuple(hashes))


def move_problems(old: Pin, new: Pin, reference: str) -> list[str]:
    """Why a new version is no move of the pin: a change of the version alone
    must not open the list. `reference` is the text of the Lean module that
    names the version."""
    problems = []
    if not new.line.startswith(f"Mojo {new.version} ("):
        problems.append(f"{INSTALLER}: version_line does not name {new.version!r}")
    if set(old.hashes) & set(new.hashes):
        problems.append(f"{INSTALLER}: a wheel of {new.version} has its old sha256")
    parts = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)(?:\.dev(\d+))?", new.version)
    nightly = f"some {parts[4]}" if parts and parts[4] else "none"
    named = re.findall(
        r"^def referenceMojo\b.*:= ⟨(.*)⟩$", reference, flags=re.MULTILINE
    )
    if not parts or named != [f"{', '.join(parts.groups()[:3])}, {nightly}"]:
        problems.append(f"{REFERENCE} does not name {new.version!r}")
    return problems


def base_problems(
    old: dict[str, int], new: dict[str, int], old_pin: Pin, new_pin: Pin, reference: str
) -> list[str]:
    """What is wrong with the change of behind.json from `old` to `new`."""
    if old_pin.version != new_pin.version:
        problems = move_problems(old_pin, new_pin, reference)
        if old:
            move = f"the pin moves from {old_pin.version} to {new_pin.version}"
            problems.append(
                f"{move}, but behind.json still lists {len(old)}; fix them first"
            )
        return problems
    return [
        f"behind.json adds {name}, but only a move of the pin may add a program"
        for name in sorted(new.keys() - old.keys())
    ]


def recorded_here(name: str, changed: set[str]) -> bool:
    """Whether the change writes the recorded result of the probe `name`: its
    own `.json`, or a cases file in its folder."""
    folder = f"tests/sweep/{Path(name).parent.as_posix()}/"
    return f"tests/sweep/{name}.json" in changed or any(
        c.startswith(folder) and c.endswith(".cases.json") for c in changed
    )


def sweep_problems(
    old: dict[str, int], new: dict[str, int], changed: set[str], moved: bool
) -> list[str]:
    """What is wrong with the change of the sweep's lists: a probe joins them
    only with its recorded result, as a new probe or a move of the pin
    records one, so that no change can excuse a probe that it breaks."""
    if moved:
        return []
    return [
        f"the sweep's lists add {name}, but this change does not record its result"
        for name in sorted(new.keys() - old.keys())
        if not recorded_here(name, changed)
    ]


def git(*args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=True
    ).stdout


def base_commit() -> str:
    if base := os.environ.get("BEHIND_BASE"):
        return git("rev-parse", "--verify", f"{base}^{{commit}}").strip()
    tips = ["HEAD"]
    try:
        tips.append(git("rev-parse", "-q", "--verify", "MERGE_HEAD").strip())
    except subprocess.CalledProcessError:
        pass
    # With two tips, git takes the base with their merge.
    return git("merge-base", "origin/main", *tips).strip()


def main(argv: list[str]) -> int:
    if argv:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        base = base_commit()
        old_pin = read_pin(git("show", f"{base}:{INSTALLER}"))
        listed = git("ls-tree", "--name-only", base, "--", BEHIND)
        old = parse_behind(git("show", f"{base}:{BEHIND}")) if listed else {}
        new = load_behind(ROOT / BEHIND)
        new_pin = read_pin((ROOT / INSTALLER).read_text())
        reference = (ROOT / REFERENCE).read_text()
    except subprocess.CalledProcessError as e:
        print(f"no base to compare with: {e.stderr.strip()}", file=sys.stderr)
        return 1
    except (OSError, ValueError) as e:
        print(f"{type(e).__name__}: {e}", file=sys.stderr)
        return 1
    problems = base_problems(old, new, old_pin, new_pin, reference)
    try:
        listed = sweep_lists(
            git("ls-tree", "-r", "--name-only", base, "--", "tests/sweep").split()
        )
        old_sweep = merge_sweep_lists({p: git("show", f"{base}:{p}") for p in listed})
        new_sweep = load_sweep_behind(ROOT)
        changed = set(git("diff", "--name-only", base, "--", "tests/sweep").split())
    except subprocess.CalledProcessError as e:
        print(f"no base to compare with: {e.stderr.strip()}", file=sys.stderr)
        return 1
    except (OSError, ValueError) as e:
        print(f"{type(e).__name__}: {e}", file=sys.stderr)
        return 1
    # The change that brings the list lists what `main` disagrees on.
    moved = old_pin.version != new_pin.version or not listed
    problems += sweep_problems(old_sweep, new_sweep, changed, moved)
    for p in problems:
        print(p, file=sys.stderr)
    print(f"behind.json: {len(new)} programs, {len(old)} at the base {base[:9]}")
    print(f"the sweep's lists: {len(new_sweep)} probes, {len(old_sweep)} at the base")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
