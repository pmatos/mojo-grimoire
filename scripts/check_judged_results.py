#!/usr/bin/env python3
"""Fails a change to the model that also edits what the model is judged by
(docs/decisions/process-verification.md#a-change-does-not-edit-its-judge, #288).

The judge is the compiler's recorded results in tests/conformance/,
tests/sweep/ and tests/gm/, the lists that excuse a disagreement, and the
code that compares. A change is of the model when it touches
lean/MojoGrimoire/, except Reference.lean, which only names the pinned
version and which a move of the pin must change. Such a change fails when it

- changes or drops a recorded result. A result belongs to its program, the
  text and the input: a program may move to another file or get another name,
  but one whose text changes is a new program, and the old one is gone. A
  rejection recorded with no class may get one, which only makes the
  comparison stricter;
- excuses a program, in known.json or in a record of
  docs/conformance/compiler-bugs/, by an entry that the decision log of the
  base does not have. One that it has was ruled and landed before the change;
- changes a definition that decides what counts as agreement (AGREEMENT).

It may add programs with their results, take programs off the lists, and add
patterns to diagnostics.json: the `conformance-test` hook checks that no
pattern moves a recorded class. The `behind-list` hook guards behind.json.

Usage: scripts/check_judged_results.py
    Compares the working tree with the base commit: $JUDGE_BASE, which CI sets
    to the merge's first parent, or else the merge base of origin/main and
    HEAD, with the merge that is being committed, if any. The base's own copy
    of this script and of the scripts that it imports decides, so that a
    change to them judges only later changes.
"""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from io import BytesIO
from pathlib import Path, PurePosixPath

from conformance_cases import SUFFIX as CASES
from conformance_cases import assemble
from conformance_input import SUFFIX as INPUT
from conformance_lists import is_entry

SCRIPT = "scripts/check_judged_results.py"
MODEL = "lean/MojoGrimoire/"
REFERENCE = "lean/MojoGrimoire/Reference.lean"
RESULTS = ("tests/conformance/", "tests/sweep/", "tests/gm/")
KNOWN = "tests/conformance/known.json"
DECISION_LOG = "docs/conformance/decision-log.md"
BUGS = "docs/conformance/compiler-bugs/"
# What decides, when `check` runs, whether the model agrees.
AGREEMENT = {
    "scripts/conformance.py": (
        "MODEL_REJECTED",
        "MODEL_FAILED",
        "programs",
        "model_result",
        "run_model",
        "compare",
        "runs_cleanly",
        "comparable",
        "recorded",
        "check",
    ),
    "scripts/conformance_compiler.py": ("Result", "lines"),
    "scripts/conformance_lists.py": ("Excuses", "is_entry", "load_known"),
    "scripts/sweep.py": ("agrees", "check"),
}
# How each kind of problem is put right.
ADVICE = {
    "result": "Record it in a pull request that changes no model code.",
    "excuse": "Land the entry first, in a pull request that changes no model code.",
    "agreement": "Change it in a pull request that changes no model code.",
}


def git(root: Path, *args: str) -> bytes:
    return subprocess.run(
        ["git", "-C", str(root), *args], capture_output=True, check=True
    ).stdout


class Tree:
    """The files of the repository at a commit, or, with no commit, in the
    working tree."""

    def __init__(self, root: Path, commit: str | None = None) -> None:
        self.root, self.commit = root, commit

    def read(self, path: str) -> str | None:
        """The text of a file, or None when there is none."""
        if self.commit is None:
            file = self.root / path
            return file.read_text() if file.is_file() else None
        try:
            return git(self.root, "show", f"{self.commit}:{path}").decode()
        except subprocess.CalledProcessError:
            return None

    def paths(self, *below: str) -> list[str]:
        """The tracked files in some directories."""
        if self.commit is None:
            found = git(self.root, "ls-files", "-z", "--", *below)
        else:
            tree = ("ls-tree", "-r", "-z", "--name-only", self.commit)
            found = git(self.root, *tree, "--", *below)
        return [p for p in found.decode().split("\0") if p]


# --- the recorded results --------------------------------------------------

# A program, as the text that tells it from every other, and its result.
Recording = tuple[str, dict]
NOT_RESULT = ("name", "statements", "files", "entry", "input")


def result_of(data: dict) -> dict:
    """A recorded result without its empty fields, which a cases file leaves
    out."""
    return {k: v for k, v in data.items() if v not in (None, [], {})}


def program_of(text: object, given: object, entry: str | None = None) -> str:
    return json.dumps([text, entry, given or {}], sort_keys=True)


def resolve(folder: PurePosixPath, name: str) -> str:
    """The path that `name` stands for in a folder."""
    return os.path.normpath(str(folder / name))


def read_cases(tree: Tree, path: str) -> dict[str, Recording]:
    """The recorded programs of a cases file, by name."""
    text = tree.read(path)
    if text is None:
        return {}
    data, template = json.loads(text), None
    if "template" in data:
        template = tree.read(resolve(PurePosixPath(path).parent, data["template"]))
    found = {}
    for case in data["cases"]:
        if "outcome" not in case:
            continue
        if "files" in case:
            source = case["files"]
        else:
            source = assemble(template or "", case["statements"])
        program = program_of(source, case.get("input"), case.get("entry"))
        result = {k: v for k, v in case.items() if k not in NOT_RESULT}
        found[f"{PurePosixPath(path).parent}/{case['name']}"] = (
            program,
            result_of(result),
        )
    return found


def read_program(tree: Tree, stem: str) -> dict[str, Recording]:
    """The program `stem.mojo` with its result, if it has one."""
    source, recorded = tree.read(f"{stem}.mojo"), tree.read(f"{stem}.json")
    if source is None or recorded is None:
        return {}
    given = tree.read(stem + INPUT)
    program = program_of(source, json.loads(given) if given else None)
    return {stem: (program, result_of(json.loads(recorded)))}


def unit_of(path: str) -> str:
    """What to read for a changed file: a cases file, or a program's path
    without its suffix."""
    if path.endswith(CASES):
        return path
    for suffix in (INPUT, ".json", ".mojo"):
        if path.endswith(suffix):
            return path.removesuffix(suffix)
    return ""


def recordings(tree: Tree, units: set[str]) -> dict[str, Recording]:
    found: dict[str, Recording] = {}
    for unit in sorted(units):
        read = read_cases if unit.endswith(CASES) else read_program
        found.update(read(tree, unit))
    return found


def cases_with(tree: Tree, templates: set[str]) -> set[str]:
    """The cases files that name one of the templates."""
    found = set()
    for path in tree.paths(*RESULTS):
        if not path.endswith(CASES):
            continue
        name = json.loads(tree.read(path) or "{}").get("template")
        if name and resolve(PurePosixPath(path).parent, name) in templates:
            found.add(path)
    return found


def keeps(old: dict, new: dict) -> bool:
    """Whether the result `new` judges the model at least as strictly as
    `old`, for the same program: it is the same, or gives a class to a
    rejection that had none."""
    if old.get("outcome") == "rejected" and "class" not in old:
        new = {k: v for k, v in new.items() if k != "class"}
    return old == new


def lost_results(base: Tree, head: Tree, changed: set[str]) -> list[str]:
    """The recorded programs of the base whose result the head does not keep."""
    files = {p for p in changed if p.startswith(RESULTS)}
    units = {unit_of(p) for p in files} - {""}
    if templates := {p for p in files if p.endswith(".template")}:
        units |= cases_with(base, templates) | cases_with(head, templates)
    old, new = recordings(base, units), recordings(head, units)
    lost = missing(old, new)
    if lost:
        # The program may also stand in a file that did not change.
        everywhere = {unit_of(p) for p in head.paths(*RESULTS)} - {""}
        lost = missing({n: old[n] for n in lost}, recordings(head, everywhere))
    return [
        f"{name}: its program or its recorded result "
        + ("changes" if name in new else "is gone")
        for name in lost
    ]


def missing(old: dict[str, Recording], new: dict[str, Recording]) -> list[str]:
    results: dict[str, list[dict]] = {}
    for program, result in new.values():
        results.setdefault(program, []).append(result)
    return [
        name
        for name, (program, result) in old.items()
        if not any(keeps(result, r) for r in results.get(program, []))
    ]


# --- the excused programs --------------------------------------------------


def new_excuses(base: Tree, head: Tree) -> list[str]:
    """The programs that the head excuses, and the base does not, by an entry
    that the base's decision log lacks."""
    log = base.read(DECISION_LOG) or ""
    return [
        f"{name}: newly excused by {entry}, which is not in the decision log yet"
        for name, entry in sorted(excused(head) - excused(base))
        if not is_entry(entry, log)
    ]


def excused(tree: Tree) -> set[tuple[str, str]]:
    """Each excused program with the entry of the decision log that excuses
    it, as conformance_lists.ruled_bugs reads them."""
    found = set(json.loads(tree.read(KNOWN) or '{"known": {}}')["known"].items())
    for path in tree.paths(BUGS):
        if path.endswith(".json"):
            bug = json.loads(tree.read(path) or "{}")
            if entry := bug.get("decision_log"):
                found |= {(p, entry) for p in bug.get("suite_programs", [])}
    return found


# --- what counts as agreement ----------------------------------------------


def definitions(text: str) -> dict[str, str]:
    """Each top-level definition of a Python module, without its docstrings,
    comments and layout."""
    found = {}
    for node in ast.parse(text).body:
        match node:
            case ast.FunctionDef(name=name) | ast.ClassDef(name=name):
                pass
            case ast.Assign(targets=[ast.Name(id=name)]):
                pass
            case ast.AnnAssign(target=ast.Name(id=name)):
                pass
            case _:
                continue
        for inner in ast.walk(node):
            body = getattr(inner, "body", None)
            documented = isinstance(inner, (ast.FunctionDef, ast.ClassDef))
            if documented and ast.get_docstring(inner) is not None:
                inner.body = body[1:]
        found[name] = ast.dump(node)
    return found


def changed_agreement(base: Tree, head: Tree, changed: set[str]) -> list[str]:
    problems = []
    for path, names in AGREEMENT.items():
        old_text = base.read(path)
        if path not in changed or old_text is None:
            continue
        old, new = definitions(old_text), definitions(head.read(path) or "")
        problems += [
            f"{path}: `{name}` decides what counts as agreement, and it "
            + ("changes" if name in new else "is gone")
            for name in names
            if name in old and old[name] != new.get(name)
        ]
    return problems


# --- the change ------------------------------------------------------------


def is_model(path: str) -> bool:
    return path.startswith(MODEL) and path != REFERENCE


def judge(base: Tree, head: Tree, changed: set[str]) -> list[str]:
    """What the change does to its own judge; none for a change that touches
    no model code."""
    if not any(map(is_model, changed)):
        return []
    problems = [
        f"{line}. {ADVICE['result']}" for line in lost_results(base, head, changed)
    ]
    if any(p == KNOWN or p.startswith(BUGS) for p in changed):
        problems += [f"{line}. {ADVICE['excuse']}" for line in new_excuses(base, head)]
    problems += [
        f"{line}. {ADVICE['agreement']}"
        for line in changed_agreement(base, head, changed)
    ]
    return problems


def base_commit(root: Path) -> str:
    if base := os.environ.get("JUDGE_BASE"):
        return git(root, "rev-parse", "--verify", f"{base}^{{commit}}").decode().strip()
    tips = ["HEAD"]
    try:
        # While a merge of main is committed, what main changed is not ours.
        tips.append(git(root, "rev-parse", "-q", "--verify", "MERGE_HEAD").decode())
    except subprocess.CalledProcessError:
        pass
    # With two tips, git takes the base with their merge.
    tips = [tip.strip() for tip in tips]
    return git(root, "merge-base", "origin/main", *tips).decode().strip()


def run_from(root: Path, base: str) -> int:
    """Runs the base's copy of this script, with the base's other scripts."""
    archive = git(root, "archive", base, "--", "scripts/*.py")
    with tempfile.TemporaryDirectory(prefix="judge-") as tmp:
        with tarfile.open(fileobj=BytesIO(archive)) as tar:
            tar.extractall(tmp, filter="data")
        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        command = [sys.executable, str(Path(tmp) / SCRIPT), str(root), base]
        return subprocess.run(command, env=env, check=False).returncode


def main(argv: list[str]) -> int:
    if argv and len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        if not argv:
            root = Path(__file__).resolve().parent.parent
            base = base_commit(root)
            if Tree(root, base).read(SCRIPT) is not None:
                return run_from(root, base)
        else:
            root, base = Path(argv[0]), argv[1]
        diff = git(root, "diff", "--name-only", "--no-renames", "-z", base)
        changed = {p for p in diff.decode().split("\0") if p}
        problems = judge(Tree(root, base), Tree(root), changed)
    except subprocess.CalledProcessError as e:
        print(f"git: {e.stderr.decode().strip()}", file=sys.stderr)
        return 1
    for p in problems:
        print(p, file=sys.stderr)
    if problems:
        print(
            "A change to the model cannot also edit what it is judged by "
            "(docs/decisions/process-verification.md#a-change-does-not-edit-its-judge).",
            file=sys.stderr,
        )
        return 1
    model = any(map(is_model, changed))
    print(
        f"judged against {base[:9]}: "
        + ("the judge is not edited" if model else "no model code changes")
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
