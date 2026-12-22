"""Tests for scripts/conformance_lists.py, and for what behind.json excuses in
scripts/conformance.py. Run by the conformance-test hook."""

import io
import json
import os
import subprocess
import tempfile
import unittest
import xml.etree.ElementTree as ET
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_lists
from conformance import check, name_of, programs
from conformance_compiler import Result
from conformance_lists import (
    BEHIND,
    DECISION_LOG,
    INSTALLER,
    REFERENCE,
    SUITE,
    Excuses,
    Judgement,
    Pin,
    base_problems,
    load_behind,
    load_known,
    main,
    merge_sweep_lists,
    move_problems,
    parse_behind,
    read_pin,
    recorded_here,
    sweep_lists,
    sweep_problems,
)


def installer(version: str, wheel: str, line: str | None = None) -> str:
    """The lines of scripts/install-mojo.sh that name a pin."""
    return (
        f'readonly version="{version}"\n'
        f'readonly version_line="{line or f"Mojo {version} (abc)"}"\n'
        f'readonly wheels=(\n    "mojo mojo-$version-x.whl {wheel * 64}"\n)\n'
    )


def reference(version: str) -> str:
    major, minor, patch, dev = version.replace("dev", "").split(".")
    return f"def referenceMojo : V := ⟨{major}, {minor}, {patch}, some {dev}⟩\n"


V1, V2 = "1.4.0.dev2026010105", "1.4.0.dev2026020105"
P1, P2 = (read_pin(installer(v, w)) for v, w in ((V1, "a"), (V2, "b")))


NAMES = {"a/b", "a/k"}
LOG = DECISION_LOG.read_text()


class Judged(unittest.TestCase):
    """What the lists make of one program's differences from the compiler."""

    LISTS = Excuses({"a/b": 5}, {"a/k": "D-0003"})

    def test_an_unlisted_program(self):
        self.assertEqual(self.LISTS.judge("a/x", []), Judgement("agree", []))
        self.assertEqual(
            self.LISTS.judge("a/x", ["one", "two"]),
            Judgement("disagree", ["one", "two"]),
        )

    def test_a_listed_disagreement_is_excused_and_says_why(self):
        for name, state, why in (
            ("a/k", "known", "known disagreement, D-0003"),
            ("a/b", "behind", "behind, #5: one; two"),
        ):
            with self.subTest(name):
                found = self.LISTS.judge(name, ["one", "two"])
                self.assertEqual(found, Judgement(state, [why]))
                self.assertTrue(found.excused)

    def test_a_listed_agreement_must_leave_its_list(self):
        for name, why in (("a/k", "known.json"), ("a/b", "behind.json")):
            with self.subTest(name):
                found = self.LISTS.judge(name, [])
                self.assertEqual(found.state, "disagree")
                self.assertIn(f"agrees, but {why} lists it under", found.lines[0])

    def test_only_a_known_bug_excuses_what_cannot_be_compared(self):
        self.assertEqual(
            self.LISTS.judge("a/b", ["crash"], comparable=False),
            Judgement("disagree", ["crash"]),
        )
        self.assertTrue(self.LISTS.judge("a/k", ["crash"], comparable=False).excused)


class TheList(unittest.TestCase):
    def test_the_suites_list_is_sound(self):
        names = {name_of(p) for p in programs()}
        self.assertEqual(Excuses(load_behind(), load_known()).problems(names, LOG), [])

    def test_each_kind_of_problem(self):
        for behind, why in (
            ({"a/c": 5}, "not a program"),
            ({"a/k": 5}, "known.json"),
            ({"a/b": "D-0003"}, "not an issue"),
            ({"a/b": True}, "not an issue"),
            ({"a/b": 0}, "not an issue"),
        ):
            with self.subTest(behind):
                found = Excuses(behind, {"a/k": "D-0003"}).problems(NAMES, LOG)
                self.assertEqual(len(found), 1)
                self.assertIn(why, found[0])
        self.assertEqual(Excuses({"a/b": 5}, {}).problems(NAMES, LOG), [])

    def test_a_malformed_list_is_named(self):
        for text in ("null", "[]", "{}", '{"behind": []}'):
            with self.subTest(text), self.assertRaisesRegex(ValueError, "behind.json"):
                parse_behind(text)


class Excused(unittest.TestCase):
    """What `check` does with one program that behind.json lists."""

    ONE = Result("finished", ("1",), exit_code=0)

    def run_check(self, expected, actual, listed="a/b", junit="") -> tuple[int, str]:
        out = io.StringIO()
        with (
            mock.patch.dict(
                os.environ, {"JUNIT_DIR": junit, "GITHUB_STEP_SUMMARY": ""}
            ),
            mock.patch("conformance.programs", return_value=[SUITE / "a" / "b.mojo"]),
            mock.patch("conformance.load_known", return_value={}),
            mock.patch("conformance.load_behind", return_value={listed: 5}),
            mock.patch("conformance.recorded", return_value=expected),
            mock.patch("conformance.run_model", return_value=actual),
            redirect_stdout(out),
            redirect_stderr(out),
        ):
            return check(["--no-build"]), out.getvalue()

    def test_a_disagreement_passes(self):
        unread = Result("error", (), None, "syntax error", 3)
        rejected = Result("rejected", (), "typeMismatch", None, 1)
        for actual in (Result("finished", ("2",), exit_code=0), rejected, unread):
            with self.subTest(actual):
                code, out = self.run_check(self.ONE, actual)
                self.assertEqual(code, 0)
                self.assertIn("a/b: behind, #5: ", out)
                self.assertIn("1 behind", out)

    def test_it_is_reported_as_skipped(self):
        with tempfile.TemporaryDirectory() as junit:
            self.run_check(self.ONE, Result("finished", ("2",)), junit=junit)
            report = ET.parse(Path(junit) / "conformance.xml").getroot()
        self.assertEqual([case.get("name") for case in report], ["a/b"])
        self.assertIsNotNone(report[0].find("skipped"))

    def test_only_the_listed_program_passes_and_the_list_is_checked(self):
        code, out = self.run_check(self.ONE, Result("finished", ("2",)), listed="a/z")
        self.assertEqual(code, 1)
        self.assertIn("1 disagree", out)
        self.assertIn("lists a/z, which is not a program", out)
        self.assertIn("not a program", self.run_check(self.ONE, self.ONE, "a/z")[1])

    def test_an_agreement_fails(self):
        code, out = self.run_check(self.ONE, self.ONE)
        self.assertEqual(code, 1)
        self.assertIn("agrees, but behind.json lists it under #5", out)

    def test_a_crash_a_stuck_run_and_a_missing_class_fail(self):
        crash = Result("error", (), None, "exit -11", -11)
        other = Result("error", (), None, "exit 4", 4)
        stuck = Result("failed", (), None, "stuck (no value)", 2)
        unclassed = Result("rejected", (), None, "a new message")
        for expected, actual in (
            (self.ONE, crash),
            (self.ONE, other),
            (self.ONE, stuck),
            (unclassed, self.ONE),
            (None, self.ONE),
        ):
            with self.subTest(actual):
                self.assertEqual(self.run_check(expected, actual)[0], 1)


class AgainstTheBase(unittest.TestCase):
    def problems(self, old, new, old_pin=P1, new_pin=P1):
        return base_problems(old, new, old_pin, new_pin, reference(new_pin.version))

    def test_only_a_move_of_the_pin_adds_a_program(self):
        self.assertEqual(self.problems({"a": 1, "b": 2}, {"a": 3}), [])
        found = self.problems({"a": 1}, {"a": 1, "b": 2, "c": 2})
        self.assertEqual(len(found), 2)
        self.assertIn("adds b", found[0])
        self.assertIn("adds c", found[1])
        self.assertEqual(self.problems({}, {"a": 1}, P1, P2), [])

    def test_the_next_move_needs_the_list_empty(self):
        for new in ({}, {"a": 1}):
            found = self.problems({"a": 1}, new, P1, P2)
            self.assertEqual(len(found), 1)
            self.assertIn("fix them first", found[0])

    def test_a_change_of_the_version_alone_is_no_move(self):
        for new, text, why in (
            (Pin(V2, P1.line, P2.hashes), reference(V2), "version_line"),
            (Pin(V2, P2.line, P1.hashes), reference(V2), "sha256"),
            (P2, reference(V1), "Reference.lean"),
            (P2, reference(V1) + "-- " + reference(V2), "Reference.lean"),
            (Pin(V1 + " ", f"Mojo {V1}  (a)", P2.hashes), reference(V1), "Reference"),
        ):
            with self.subTest(why):
                found = move_problems(P1, new, text)
                self.assertEqual(len(found), 1, found)
                self.assertIn(why, found[0])
                self.assertEqual(base_problems({}, {"a": 1}, P1, new, text), found)

    def test_one_kept_wheel_is_no_move(self):
        old = Pin(V1, P1.line, ("a", "b", "c"))
        new = Pin(V2, P2.line, ("d", "b", "e"))
        self.assertEqual(len(move_problems(old, new, reference(V2))), 1)

    def test_the_pin_of_this_repository_is_read_whole(self):
        root = conformance_lists.ROOT
        pin = read_pin((root / INSTALLER).read_text())
        self.assertEqual(len(pin.hashes), 3)
        old = Pin("0.0.0", "", ())
        self.assertEqual(move_problems(old, pin, (root / REFERENCE).read_text()), [])
        one = installer(V1, "a")
        two = one + '    "mojo-libs libs.whl ' + "b" * 64 + '" # kept\n'
        for text in ("", one + one, one.replace(".whl", ""), two):
            with self.assertRaises(ValueError):
                read_pin(text)


class SweepList(unittest.TestCase):
    """tests/sweep/behind.json: a probe joins it only with its recording."""

    def test_a_probe_joins_with_its_own_recording(self):
        changed = {"tests/sweep/operand-order/e_x.json"}
        self.assertEqual(
            sweep_problems({}, {"operand-order/e_x": 1582}, changed, False), []
        )

    def test_a_probe_joins_with_a_cases_file_of_its_folder(self):
        self.assertTrue(
            recorded_here("generated/run_1", {"tests/sweep/generated/run.cases.json"})
        )
        self.assertFalse(
            recorded_here("generated/run_1", {"tests/sweep/other/run.cases.json"})
        )

    def test_a_probe_that_a_change_breaks_cannot_join(self):
        problems = sweep_problems({"a/b": 1}, {"a/b": 1, "a/c": 1}, set(), False)
        self.assertEqual(len(problems), 1)
        self.assertIn("a/c", problems[0])

    def test_a_move_of_the_pin_may_add_any(self):
        self.assertEqual(sweep_problems({}, {"a/c": 1}, set(), True), [])

    def test_leaving_the_list_always_passes(self):
        self.assertEqual(sweep_problems({"a/c": 1}, {}, set(), False), [])


class SweepLists(unittest.TestCase):
    """The shared list of the sweep and each folder's own."""

    def test_the_lists_are_the_shared_one_and_each_folders(self):
        paths = [
            "tests/sweep/behind.json",
            "tests/sweep/f/behind.json",
            "tests/sweep/f/g/behind.json",
            "tests/sweep/f/a.json",
            "tests/conformance/behind.json",
        ]
        self.assertEqual(
            sweep_lists(paths), ["tests/sweep/behind.json", "tests/sweep/f/behind.json"]
        )

    def test_the_lists_merge(self):
        texts = {
            "tests/sweep/behind.json": json.dumps({"behind": {"g/b": 2}}),
            "tests/sweep/f/behind.json": json.dumps({"behind": {"f/a": 1}}),
        }
        self.assertEqual(merge_sweep_lists(texts), {"f/a": 1, "g/b": 2})

    def test_a_folder_lists_only_its_own_probes(self):
        texts = {"tests/sweep/f/behind.json": json.dumps({"behind": {"g/a": 1}})}
        with self.assertRaisesRegex(ValueError, "not in f/"):
            merge_sweep_lists(texts)

    def test_a_probe_is_in_one_list(self):
        texts = {
            "tests/sweep/behind.json": json.dumps({"behind": {"f/a": 1}}),
            "tests/sweep/f/behind.json": json.dumps({"behind": {"f/a": 1}}),
        }
        with self.assertRaisesRegex(ValueError, "as another list does"):
            merge_sweep_lists(texts)


class InARepository(unittest.TestCase):
    """`main` in a repository whose origin/main is the first commit."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        # A hook runs with git's variables set, which would name the real
        # repository.
        clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        clean.pop("BEHIND_BASE", None)
        for patch in (
            mock.patch.dict(os.environ, clean, clear=True),
            mock.patch("conformance_lists.ROOT", self.root),
        ):
            patch.start()
            self.addCleanup(patch.stop)
        self.git("init", "-q")

    def git(self, *args):
        who = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
        subprocess.run(
            ["git", "-C", str(self.root), *who, *args], check=True, capture_output=True
        )

    def write(self, pin, behind):
        version, wheel = (V1, "a") if pin == "v1" else (V2, "b")
        files = {
            INSTALLER: installer(version, wheel),
            REFERENCE: reference(version),
        }
        if behind is not None:
            files[BEHIND] = json.dumps({"behind": behind})
        for name, text in files.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)

    def base(self, pin, behind):
        self.write(pin, behind)
        self.git("add", "-A")
        self.git("commit", "-qm", "base")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def run_main(self) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            return main([]), out.getvalue()

    def write_sweep(self, behind, folder=""):
        path = self.root / "tests" / "sweep" / folder / "behind.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps({"behind": behind}))

    def test_the_first_probe_list_may_hold_any_probe(self):
        self.base("v1", {})
        self.write_sweep({"f/a": 1582})
        self.assertEqual(self.run_main()[0], 0)

    def test_a_probe_joins_only_with_its_recording(self):
        self.write_sweep({})
        self.base("v1", {})
        self.write_sweep({"f/a": 1582})
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("f/a", out)
        (self.root / "tests" / "sweep" / "f").mkdir(parents=True)
        (self.root / "tests" / "sweep" / "f" / "a.json").write_text("{}")
        self.git("add", "-A")
        self.assertEqual(self.run_main()[0], 0)

    def test_a_folder_list_is_one_of_the_lists(self):
        self.write_sweep({"f/a": 1582})
        self.base("v1", {})
        # Moving an entry to its folder's list adds nothing.
        self.write_sweep({})
        self.write_sweep({"f/a": 1582}, "f")
        self.assertEqual(self.run_main()[0], 0)
        self.write_sweep({"f/a": 1582, "f/b": 1582}, "f")
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("add f/b", out)

    def test_the_first_list_and_a_shorter_one_pass(self):
        self.base("v1", None)
        self.write("v1", {})
        self.assertEqual(self.run_main()[0], 0)
        self.base("v1", {"a": 1, "b": 2})
        self.write("v1", {"b": 2})
        self.assertEqual(self.run_main()[0], 0)

    def test_the_file_cannot_come_with_programs(self):
        self.base("v1", None)
        self.write("v1", {"a": 1})
        self.assertEqual(self.run_main()[0], 1)

    def test_a_branch_older_than_the_last_move_passes(self):
        self.base("v1", {})
        self.git("checkout", "-qb", "branch")
        self.write("v1", {})
        (self.root / "other").write_text("x")
        self.git("add", "-A")
        self.git("commit", "-qm", "work")
        self.git("checkout", "-q", "-")
        self.base("v2", {"a": 1, "b": 2})
        self.git("checkout", "-q", "branch")
        self.assertEqual(self.run_main()[0], 0)
        # While main is merged in, its entries are not the branch's.
        self.git("merge", "-q", "--no-commit", "--no-ff", "origin/main")
        self.assertEqual(self.run_main()[0], 0)
        self.write("v2", {"a": 1, "b": 2, "c": 3})
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("adds c", out)
        self.assertNotIn("adds a", out)

    def test_merging_an_older_branch_keeps_the_newer_base(self):
        self.base("v1", {})
        self.git("branch", "old")
        self.base("v2", {"a": 1})
        self.git("checkout", "-q", "old")
        (self.root / "other").write_text("x")
        self.git("add", "-A")
        self.git("commit", "-qm", "work")
        self.git("checkout", "-qb", "new", "origin/main")
        self.git("merge", "-q", "--no-commit", "--no-ff", "old")
        self.write("v2", {"a": 1, "c": 3})
        self.assertEqual(self.run_main()[0], 1)

    def test_an_added_program_fails_unless_the_pin_moves(self):
        self.base("v1", {})
        self.write("v1", {"a": 1})
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("adds a", out)
        self.write("v2", {"a": 1})
        self.assertEqual(self.run_main()[0], 0)

    def test_the_base_may_be_named(self):
        self.base("v1", {})
        self.write("v1", {"a": 1})
        self.git("commit", "-qam", "change")
        with mock.patch.dict(os.environ, {"BEHIND_BASE": "HEAD^1"}):
            self.assertEqual(self.run_main()[0], 1)
        with mock.patch.dict(os.environ, {"BEHIND_BASE": "no-such-commit"}):
            code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("no base", out)

    def test_no_base_fails(self):
        self.write("v1", {})
        code, out = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("no base", out)


if __name__ == "__main__":
    unittest.main()
