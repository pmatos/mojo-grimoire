"""Tests for scripts/conformance_lists.py, and for what behind.json excuses in
scripts/conformance.py. Run by the conformance-test hook."""

import io
import json
import os
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_lists
from conformance import check, name_of, programs
from conformance_compiler import Result
from conformance_lists import (
    BEHIND,
    INSTALLER,
    SUITE,
    base_problems,
    check_behind,
    load_behind,
    load_known,
    main,
    pinned_version,
)


class TheList(unittest.TestCase):
    def test_the_suites_list_is_sound(self):
        names = {name_of(p) for p in programs()}
        self.assertEqual(check_behind(load_behind(), load_known(), names), [])

    def test_each_kind_of_problem(self):
        for behind, why in (
            ({"a/c": 5}, "not a program"),
            ({"a/k": 5}, "known.json"),
            ({"a/b": "D-0003"}, "not an issue"),
            ({"a/b": True}, "not an issue"),
            ({"a/b": 0}, "not an issue"),
        ):
            with self.subTest(behind):
                found = check_behind(behind, {"a/k": "D-0003"}, {"a/b", "a/k"})
                self.assertEqual(len(found), 1)
                self.assertIn(why, found[0])
        self.assertEqual(check_behind({"a/b": 5}, {}, {"a/b"}), [])


class Excused(unittest.TestCase):
    """What `check` does with one program that behind.json lists."""

    ONE = Result("finished", ("1",), exit_code=0)

    def run_check(self, expected, actual) -> tuple[int, str]:
        out = io.StringIO()
        with (
            mock.patch.dict(os.environ, {"JUNIT_DIR": "", "GITHUB_STEP_SUMMARY": ""}),
            mock.patch("conformance.programs", return_value=[SUITE / "a" / "b.mojo"]),
            mock.patch("conformance.load_known", return_value={}),
            mock.patch("conformance.load_behind", return_value={"a/b": 5}),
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
                self.assertIn("behind, #5", out)
                self.assertIn("1 behind", out)

    def test_an_agreement_fails(self):
        code, out = self.run_check(self.ONE, self.ONE)
        self.assertEqual(code, 1)
        self.assertIn("agrees, but behind.json lists it under #5", out)

    def test_a_crash_a_stuck_run_and_a_missing_class_fail(self):
        crash = Result("error", (), None, "exit -11", -11)
        stuck = Result("failed", (), None, "stuck (no value)", 2)
        unclassed = Result("rejected", (), None, "a new message")
        for expected, actual in (
            (self.ONE, crash),
            (self.ONE, stuck),
            (unclassed, self.ONE),
            (None, self.ONE),
        ):
            with self.subTest(actual):
                self.assertEqual(self.run_check(expected, actual)[0], 1)


class AgainstTheBase(unittest.TestCase):
    def test_only_a_move_of_the_pin_adds_a_program(self):
        self.assertEqual(base_problems({"a": 1, "b": 2}, {"a": 3}, "v1", "v1"), [])
        found = base_problems({"a": 1}, {"a": 1, "b": 2}, "v1", "v1")
        self.assertEqual(len(found), 1)
        self.assertIn("adds b", found[0])
        self.assertEqual(base_problems({}, {"a": 1}, "v1", "v2"), [])

    def test_the_next_move_needs_the_list_empty(self):
        for new in ({}, {"a": 1}):
            found = base_problems({"a": 1}, new, "v1", "v2")
            self.assertIn("fix them first", found[0])

    def test_the_installer_names_one_version(self):
        installer = (conformance_lists.ROOT / INSTALLER).read_text()
        self.assertRegex(pinned_version(installer), r"^\d+\.\d+")
        with self.assertRaises(ValueError):
            pinned_version("")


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
        files = {INSTALLER: f'readonly version="{pin}"\n'}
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

    def test_the_first_list_and_a_shorter_one_pass(self):
        self.base("v1", None)
        self.write("v1", {})
        self.assertEqual(self.run_main()[0], 0)
        self.base("v1", {"a": 1, "b": 2})
        self.write("v1", {"b": 2})
        self.assertEqual(self.run_main()[0], 0)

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
