"""Tests for scripts/sweep.py. Run: python scripts/test_sweep.py"""

import io
import os
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest import mock

import sweep
from conformance_compiler import Result
from sweep import check, kind, list_problems, main, parse_args, run, verdict

RUN_1 = Result("finished", ("1",))
RUN_2 = Result("finished", ("2",))
TYPE = Result("rejected", (), "typeMismatch")
FLOW = Result("rejected", (), "uninitializedUse")
NO_CLASS = Result("rejected", (), None)
BROKEN = Result("error", (), None, "timed out")


class Kind(unittest.TestCase):
    def test_agree_on_both(self):
        self.assertEqual(kind(TYPE, TYPE, TYPE), "agree")

    def test_fixed(self):
        self.assertEqual(kind(TYPE, FLOW, TYPE), "fixed")

    def test_disagree_on_both_even_when_the_result_changes(self):
        self.assertEqual(kind(RUN_1, TYPE, FLOW), "disagree")

    def test_a_change_of_rejection_class(self):
        self.assertEqual(kind(TYPE, TYPE, FLOW), "class changed")

    def test_a_run_that_becomes_a_rejection_regresses(self):
        self.assertEqual(kind(RUN_1, RUN_1, TYPE), "regressed")

    def test_a_rejection_that_becomes_a_run_regresses(self):
        self.assertEqual(kind(TYPE, TYPE, RUN_1), "regressed")

    def test_other_printed_lines_regress(self):
        self.assertEqual(kind(RUN_1, RUN_1, RUN_2), "regressed")

    def test_a_run_that_breaks_regresses(self):
        self.assertEqual(kind(TYPE, TYPE, BROKEN), "regressed")

    def test_a_rejection_with_no_class_agrees_with_any_rejection(self):
        self.assertEqual(kind(NO_CLASS, TYPE, FLOW), "agree")

    def test_a_rejection_with_no_class_that_becomes_a_run_regresses(self):
        self.assertEqual(kind(NO_CLASS, TYPE, RUN_1), "regressed")


class Run(unittest.TestCase):
    def test_a_run_that_cannot_start_is_an_error(self):
        with mock.patch.object(sweep, "run_model", side_effect=OSError("gone")):
            self.assertEqual(run(Path("p.mojo"), Path("m")).outcome, "error")


class Arguments(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.exe = Path(self.dir.name) / "m"
        self.exe.write_text("")
        self.exe.chmod(0o755)

    def test_both_builds_are_needed(self):
        with self.assertRaises(ValueError):
            parse_args(["--base", str(self.exe)])

    def test_a_missing_executable_is_refused(self):
        with self.assertRaises(ValueError):
            parse_args(["--base", "/nonexistent/a", "--head", "/nonexistent/b"])

    def test_a_file_that_cannot_run_is_refused(self):
        self.exe.chmod(0o644)
        with self.assertRaises(ValueError):
            parse_args(["--base", str(self.exe), "--head", str(self.exe)])

    def test_a_relative_executable_is_made_absolute(self):
        cwd = os.getcwd()
        os.chdir(self.dir.name)
        self.addCleanup(os.chdir, cwd)
        base, head, _, _ = parse_args(["--base", "m", "--head", "m"])
        self.assertEqual((base, head), (self.exe.resolve(), self.exe.resolve()))

    def test_jobs_and_programs(self):
        prog = Path(self.dir.name) / "p.mojo"
        prog.write_text("")
        e = str(self.exe)
        found = parse_args(["--base", e, "--head", e, "--jobs", "3", str(prog)])
        self.assertEqual(found, (self.exe, self.exe, 3, [prog.resolve()]))

    def test_main_reports_a_bad_argument(self):
        err = io.StringIO()
        with redirect_stderr(err):
            self.assertEqual(main(["--nope"]), 2)
        self.assertIn("both --base MODEL and --head MODEL", err.getvalue())

    def test_a_sweep_that_compares_nothing_fails(self):
        prog = Path(self.dir.name) / "p.mojo"
        prog.write_text("")
        e = str(self.exe)
        with redirect_stderr(io.StringIO()):
            self.assertEqual(main(["--base", e, "--head", e, str(prog)]), 2)


class Guard(unittest.TestCase):
    """`check`, which runs every recorded probe and lets only those that
    tests/sweep/behind.json lists disagree."""

    def test_the_verdict_on_one_probe(self):
        behind = {"f/listed": 1582}
        self.assertIsNone(verdict("f/plain", True, behind))
        self.assertIsNone(verdict("f/listed", False, behind))
        self.assertIn("take it off", verdict("f/listed", True, behind))
        self.assertIn("does not list it", verdict("f/plain", False, behind))

    def test_the_list_names_programs_and_issues(self):
        problems = list_problems({"f/a": 1, "f/gone": 2, "f/b": "x"}, {"f/a", "f/b"})
        self.assertEqual(len(problems), 2)
        self.assertTrue(any("f/gone" in p for p in problems))
        self.assertTrue(any("not an issue" in p for p in problems))

    def run_check(self, results, behind):
        """`check` on the probes `results`, name to (recorded, model)."""
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        paths = []
        for name in results:
            path = root / f"{name}.mojo"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("")
            paths.append(path)
        by_path = dict(zip(paths, results.values()))
        out, err = io.StringIO(), io.StringIO()
        with (
            mock.patch.object(sweep, "SWEEP", root),
            mock.patch.object(sweep, "programs", return_value=paths),
            mock.patch.object(
                sweep,
                "name_of",
                side_effect=lambda p, r: p.relative_to(r).with_suffix("").as_posix(),
            ),
            mock.patch.object(sweep, "recorded", side_effect=lambda p: by_path[p][0]),
            mock.patch.object(sweep, "run", side_effect=lambda p, m: by_path[p][1]),
            mock.patch.object(sweep, "load_behind", return_value=behind),
            mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": ""}),
            mock.patch("sys.stdout", out),
            redirect_stderr(err),
        ):
            return check(["--no-build"]), out.getvalue(), err.getvalue()

    def test_listed_disagreements_and_unrecorded_probes_pass(self):
        code, out, _ = self.run_check(
            {"f/a": (RUN_1, RUN_1), "f/b": (RUN_1, RUN_2), "f/c": (None, RUN_1)},
            {"f/b": 1582},
        )
        self.assertEqual(code, 0)
        self.assertIn(
            "2 recorded probes: 1 agree, 1 behind, 0 disagree; 1 not recorded", out
        )

    def test_an_unlisted_disagreement_fails(self):
        code, _, err = self.run_check({"f/a": (RUN_1, RUN_2)}, {})
        self.assertEqual(code, 1)
        self.assertIn("f/a: disagrees", err)

    def test_a_listed_probe_that_agrees_fails(self):
        code, _, err = self.run_check({"f/a": (TYPE, TYPE)}, {"f/a": 1595})
        self.assertEqual(code, 1)
        self.assertIn("take it off", err)

    def test_an_unclassed_rejection_agrees_on_its_lines(self):
        code, _, _ = self.run_check({"f/a": (NO_CLASS, FLOW)}, {})
        self.assertEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
