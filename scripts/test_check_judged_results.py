"""Tests for scripts/check_judged_results.py, on small repositories.
Run by the judged-results-test hook."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_judged_results as judged
from check_judged_results import AGREEMENT, SCRIPT, Tree, definitions, git, judge

HERE = Path(__file__).resolve().parent
MODEL = "lean/MojoGrimoire/Check/Env.lean"
REJECTED = {"outcome": "rejected", "stdout": [], "class": None, "diagnostic": "no"}
ONE = "tests/conformance/basics/one"
CASES = "tests/sweep/names/n.cases.json"
TEMPLATE = "tests/sweep/names/n.template"


def finished(*lines: str) -> dict:
    return {"outcome": "finished", "stdout": list(lines), "class": None}


def cases(**programs: dict) -> dict:
    rows = [{"name": n, "statements": [n[0]], **r} for n, r in programs.items()]
    return {"template": "n.template", "cases": rows}


BASE = {
    MODEL: "def a := 1\n",
    "lean/MojoGrimoire/Reference.lean": "def referenceMojo := 1\n",
    f"{ONE}.mojo": "one\n",
    f"{ONE}.json": finished("1"),
    "tests/sweep/lists/bad.mojo": "bad\n",
    "tests/sweep/lists/bad.json": REJECTED,
    TEMPLATE: "def main():\n#each\n    $body\n#end\n",
    CASES: cases(a1={"outcome": "finished", "stdout": ["a"]}, b1=REJECTED, c1={}),
    "tests/conformance/known.json": {"known": {"basics/one": "D-0001"}},
    "docs/conformance/decision-log.md": "### D-0001: a\n\n### D-0002: b\n",
    "docs/conformance/compiler-bugs/d0001.json": {"decision_log": "D-0001"},
    "scripts/conformance.py": '''def compare(a, b):
    """How they differ."""
    return a == b  # the same


def main():
    return 0
''',
}


class Judged(unittest.TestCase):
    def setUp(self):
        # A commit hook runs with GIT_DIR and similar set for this repository,
        # which the git commands below would then change.
        clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env = mock.patch.dict(os.environ, clean, clear=True)
        env.start()
        self.addCleanup(env.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.write(BASE)
        self.base = self.commit()

    def git(self, *args: str) -> str:
        who = ("-c", "user.name=t", "-c", "user.email=t@example.com")
        off = ("-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null")
        return git(self.root, *who, *off, *args).decode().strip()

    def commit(self) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "x")
        return self.git("rev-parse", "HEAD")

    def write(self, files: dict) -> None:
        for path, content in files.items():
            file = self.root / path
            if content is None:
                file.unlink(missing_ok=True)
                continue
            file.parent.mkdir(parents=True, exist_ok=True)
            text = content if isinstance(content, str) else json.dumps(content)
            file.write_text(text)

    def problems(self, files: dict, model: bool = True) -> list[str]:
        """What is wrong with a change of `files`, and of the model."""
        self.write({**({MODEL: "def a := 2\n"} if model else {}), **files})
        self.git("add", "-A")
        changed = self.git("diff", "--name-only", "--no-renames", self.base)
        return judge(
            Tree(self.root, self.base), Tree(self.root), set(changed.split("\n"))
        )

    def assert_fails(self, files: dict, *says: str) -> None:
        found = self.problems(files)
        self.assertEqual(len(found), 1, found)
        for text in says:
            self.assertIn(text, found[0])
        # The same change passes on its own.
        self.git("checkout", "-q", self.base, "--", MODEL)
        self.assertEqual(self.problems(files, model=False), [])


class Results(Judged):
    def test_a_change_of_the_model_alone(self):
        self.assertEqual(self.problems({}), [])

    def test_a_changed_result(self):
        self.assert_fails({f"{ONE}.json": finished("2")}, "basics/one", "changes")

    def test_a_deleted_result(self):
        self.assert_fails({f"{ONE}.json": None}, "basics/one", "is gone")

    def test_a_deleted_program(self):
        files = {f"{ONE}.json": None, f"{ONE}.mojo": None}
        self.assert_fails(files, "basics/one", "is gone")

    def test_a_program_that_is_edited_under_its_result(self):
        self.assert_fails({f"{ONE}.mojo": "two\n"}, "basics/one", "changes")

    def test_a_program_given_an_input(self):
        self.assert_fails({f"{ONE}.input.json": {"args": ["x"]}}, "basics/one")

    def test_a_case(self):
        changed = {"outcome": "finished", "stdout": ["z"]}
        self.assert_fails({CASES: cases(a1=changed, b1=REJECTED)}, "names/a1")

    def test_a_deleted_case(self):
        self.assert_fails({CASES: cases(b1=REJECTED)}, "names/a1", "is gone")

    def test_an_edited_template(self):
        found = self.problems(
            {TEMPLATE: "def main():\n    x()\n#each\n    $body\n#end\n"}
        )
        self.assertEqual(len(found), 2, found)

    def test_a_class_given_to_an_unclassed_rejection(self):
        classed = {**REJECTED, "class": "typeMismatch"}
        files = {
            "tests/sweep/lists/bad.json": classed,
            CASES: cases(a1={"outcome": "finished", "stdout": ["a"]}, b1=classed),
        }
        self.assertEqual(self.problems(files), [])

    def test_a_class_with_another_change(self):
        other = {**REJECTED, "class": "typeMismatch", "diagnostic": "other"}
        self.assert_fails({"tests/sweep/lists/bad.json": other}, "lists/bad")

    def test_another_class(self):
        self.write({f"{ONE}.json": {**REJECTED, "class": "typeMismatch"}})
        self.base = self.commit()
        other = {**REJECTED, "class": "duplicate"}
        self.assert_fails({f"{ONE}.json": other}, "basics/one")

    def test_added_programs(self):
        files = {
            "tests/conformance/basics/two.mojo": "two\n",
            "tests/conformance/basics/two.json": finished("2"),
            CASES: cases(
                a1={"outcome": "finished", "stdout": ["a"]},
                b1=REJECTED,
                c1=finished("c"),
                d1=finished("d"),
            ),
        }
        self.assertEqual(self.problems(files), [])

    def test_a_program_that_moves(self):
        body = "def main():\n    a\n"
        files = {
            f"{ONE}.mojo": None,
            f"{ONE}.json": None,
            "tests/conformance/lists/uno.mojo": "one\n",
            "tests/conformance/lists/uno.json": finished("1"),
            # A case that becomes a program of its own.
            CASES: cases(b1=REJECTED),
            "tests/conformance/basics/a.mojo": body,
            "tests/conformance/basics/a.json": finished("a"),
        }
        self.assertEqual(self.problems(files), [])

    def test_a_duplicate_that_goes(self):
        twin = "tests/sweep/lists/twin"
        self.write({f"{twin}.mojo": "one\n", f"{twin}.json": finished("1")})
        self.base = self.commit()
        files = {f"{twin}.mojo": None, f"{twin}.json": None}
        self.assertEqual(self.problems(files), [])

    def test_a_program_of_several_files(self):
        case = {"name": "m", "files": {"main.mojo": "a", "b.mojo": "b"}}
        path = "tests/sweep/modules/m.cases.json"
        self.write({path: {"cases": [{**case, **finished("1")}]}})
        self.base = self.commit()
        case["files"] = {"main.mojo": "a", "b.mojo": "c"}
        self.assert_fails({path: {"cases": [{**case, **finished("1")}]}}, "modules/m")

    def test_a_move_of_the_pin_may_record_again(self):
        files = {
            "lean/MojoGrimoire/Reference.lean": "def referenceMojo := 2\n",
            f"{ONE}.json": finished("2"),
        }
        self.assertEqual(self.problems(files, model=False), [])


class Lists(Judged):
    KNOWN = "tests/conformance/known.json"
    BUG = "docs/conformance/compiler-bugs/d0003.json"
    LOG = "docs/conformance/decision-log.md"

    def known(self, **more: str) -> dict:
        return {"known": {"basics/one": "D-0001", **more}}

    def test_an_excuse_by_an_entry_of_the_same_change(self):
        log = BASE[self.LOG] + "\n### D-0003: c\n"
        files = {self.KNOWN: self.known(two="D-0003"), self.LOG: log}
        self.assert_fails(files, "two", "D-0003")

    def test_an_excuse_by_an_entry_that_landed(self):
        files = {self.KNOWN: self.known(two="D-0002")}
        self.assertEqual(self.problems(files), [])

    def test_an_excuse_that_goes(self):
        self.assertEqual(self.problems({self.KNOWN: {"known": {}}}), [])

    def test_a_record_that_excuses_a_program(self):
        bug = {"decision_log": "D-0003", "suite_programs": ["basics/one"]}
        self.assert_fails({self.BUG: bug}, "basics/one", "D-0003")

    def test_a_record_that_excuses_none(self):
        for bug in (
            {"decision_log": None, "suite_programs": ["basics/one"]},
            {"decision_log": "D-0003"},
        ):
            with self.subTest(bug=bug):
                self.assertEqual(self.problems({self.BUG: bug}), [])


class Agreement(Judged):
    PATH = "scripts/conformance.py"

    def test_a_changed_comparison(self):
        text = BASE[self.PATH].replace("a == b", "True")
        self.assert_fails({self.PATH: text}, "`compare`", "changes")

    def test_a_removed_comparison(self):
        text = "def main():\n    return 0\n"
        self.assert_fails({self.PATH: text}, "`compare`", "is gone")

    def test_what_changes_no_comparison(self):
        text = BASE[self.PATH].replace("How they differ.", "Whether they do.")
        text = text.replace("  # the same", "").replace("return 0", "return 1")
        self.assertEqual(self.problems({self.PATH: text}), [])

    def test_every_name_is_defined(self):
        """A definition that moves takes its line of AGREEMENT with it."""
        for path, names in AGREEMENT.items():
            found = definitions((HERE.parent / path).read_text())
            self.assertEqual([n for n in names if n not in found], [], path)


class TheBaseDecides(Judged):
    """The script as the hook runs it."""

    def setUp(self):
        super().setUp()
        (self.root / "scripts").mkdir(exist_ok=True)
        for script in HERE.glob("*.py"):
            shutil.copy(script, self.root / "scripts")
        self.base = self.commit()

    def run_hook(self, **env: str) -> subprocess.CompletedProcess:
        self.git("add", "-A")
        return subprocess.run(
            [sys.executable, str(self.root / SCRIPT)],
            env={**os.environ, **(env or {"JUDGE_BASE": self.base})},
            capture_output=True,
            text=True,
            check=False,
        )

    def test_it_passes_and_fails(self):
        self.write({MODEL: "def a := 2\n"})
        done = self.run_hook()
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.assertIn("the judge is not edited", done.stdout)
        self.write({f"{ONE}.json": finished("2")})
        done = self.run_hook()
        self.assertEqual(done.returncode, 1)
        self.assertIn("basics/one", done.stderr)

    def test_a_change_to_the_check_does_not_judge_itself(self):
        text = (self.root / SCRIPT).read_text()
        lenient = text.replace("    return old == new\n", "    return True\n")
        self.assertNotEqual(text, lenient)
        self.write({MODEL: "2\n", f"{ONE}.json": finished("2"), SCRIPT: lenient})
        self.assertEqual(self.run_hook().returncode, 1)

    def test_a_base_without_the_check(self):
        self.write({SCRIPT: None})
        self.base = self.commit()
        shutil.copy(judged.__file__, self.root / SCRIPT)
        self.write({MODEL: "2\n", f"{ONE}.json": finished("2")})
        self.assertEqual(self.run_hook().returncode, 1)

    def test_a_merge_of_main(self):
        """What main recorded is not the change of the branch that merges it,
        neither before the merge is committed nor after."""
        self.write({f"{ONE}.json": finished("2")})
        self.git("update-ref", "refs/remotes/origin/main", self.commit())
        self.git("checkout", "-q", "-b", "work", self.base)
        self.write({MODEL: "def a := 2\n"})
        self.commit()
        local = {"JUDGE_BASE": ""}
        self.git("merge", "-q", "--no-commit", "--no-ff", "main")
        done = self.run_hook(**local)
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.commit()
        self.assertEqual(self.run_hook(**local).returncode, 0)
        self.write({f"{ONE}.json": finished("3")})
        self.assertEqual(self.run_hook(**local).returncode, 1)

    def test_no_such_base(self):
        self.base = "nowhere"
        done = self.run_hook()
        self.assertEqual(done.returncode, 1)
        self.assertIn("git:", done.stderr)


if __name__ == "__main__":
    unittest.main()
