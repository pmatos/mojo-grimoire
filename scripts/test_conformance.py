"""Tests for scripts/conformance.py. Run: python scripts/test_conformance.py"""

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

import conformance_compiler
from conformance import (
    SUITE,
    check,
    compare,
    levels,
    load_patterns,
    model_result,
    name_of,
    programs,
    record,
    runs_cleanly,
)
from conformance_compiler import (
    Result,
    level_differences,
    same_first_error,
)
from conformance_lists import Excuses, ruled_bugs


class TypeDiagnostics(unittest.TestCase):
    def test_dynamic_value_in_subscript(self):
        patterns = load_patterns()
        message = "cannot use a dynamic value in subscript"
        self.assertEqual(
            conformance_compiler.classify(message, patterns), "valueAsType"
        )
        for other in (
            "note: " + message,
            message + "s",
            "cannot use a dynamic value in a subscript",
        ):
            with self.subTest(other=other):
                self.assertIsNone(conformance_compiler.classify(other, patterns))


class ModelOutput(unittest.TestCase):
    def test_finished(self):
        r = model_result(0, "a 1\nb\n", "")
        self.assertEqual(r, Result("finished", ("a 1", "b")))

    def test_rejected(self):
        r = model_result(1, "", "rejected: implicitCopy in main\n")
        self.assertEqual((r.outcome, r.error_class), ("rejected", "implicitCopy"))

    def test_rejected_without_location(self):
        r = model_result(1, "", "rejected: duplicate in \n")
        self.assertEqual((r.outcome, r.error_class), ("rejected", "duplicate"))
        self.assertIsNone(r.detail)

    def test_failed_keeps_output(self):
        r = model_result(2, "before\n", "run-time error: divisionByZero\n")
        self.assertEqual(r.outcome, "failed")
        self.assertEqual(r.stdout, ("before",))
        self.assertEqual(r.detail, "divisionByZero")

    def test_syntax_error_is_an_error(self):
        r = model_result(3, "", "syntax error: line 2: expected a name\n")
        self.assertEqual(r.outcome, "error")
        self.assertIn("line 2", r.detail)


class Compare(unittest.TestCase):
    def test_agreement(self):
        r = Result("finished", ("1",))
        self.assertEqual(compare(r, r), [])

    def test_outcome_differs(self):
        found = compare(Result("finished", ()), Result("rejected", (), "x"))
        self.assertEqual(len(found), 1)
        self.assertIn("outcome", found[0])

    def test_output_differs(self):
        found = compare(Result("finished", ("1",)), Result("finished", ("2",)))
        self.assertIn("output", found[0])

    def test_rejection_class(self):
        exp = Result("rejected", (), "implicitCopy")
        self.assertEqual(compare(exp, Result("rejected", (), "implicitCopy")), [])
        self.assertIn("class", compare(exp, Result("rejected", (), "typeMismatch"))[0])
        unclassified = Result("rejected", (), None)
        self.assertIn("no class", compare(unclassified, exp)[0])

    def test_failure_compares_output_not_class(self):
        exp = Result("failed", ("before",), None, "abort")
        act = Result("failed", ("before",), None, "indexOutOfBounds")
        self.assertEqual(compare(exp, act), [])

    def test_stuck_is_never_agreement(self):
        exp = Result("failed", ())
        act = Result("failed", (), None, "stuck (no value)")
        self.assertIn("stuck", compare(exp, act)[0])
        self.assertIn("stuck", runs_cleanly(act)[0])

    def test_error_is_never_agreement(self):
        act = Result("error", (), None, "syntax error")
        self.assertIn("could not run", compare(Result("finished", ()), act)[0])


class StringDiagnostics(unittest.TestCase):
    def test_only_the_ambiguous_utf8_diagnostics(self):
        from conformance import load_patterns

        patterns = load_patterns()
        for case, kind in (
            ("length", "Length"),
            ("length_method", "Length"),
            ("positional_index", "Index"),
            ("contiguous_slice", "Slice"),
        ):
            with self.subTest(case=case):
                path = SUITE / "rejected" / f"string_{case}.json"
                message = json.loads(path.read_text())["diagnostic"]
                classify = conformance_compiler.classify
                self.assertEqual(classify(message, patterns), "ambiguousString" + kind)
                self.assertIsNone(
                    classify(message.replace("UTF-8", "UTF-16"), patterns)
                )
                self.assertIsNone(classify(f"unrelated '{message}'", patterns))


class Reports(unittest.TestCase):
    def test_known_disagreement_is_distinct_from_a_new_failure(self):
        cases = ["area/pass", "area/known", "area/fail", "area/missing"]
        expected = Result("finished", ("ok",))
        mismatch = Result("finished", ("wrong",))
        with (
            tempfile.TemporaryDirectory() as directory,
            mock.patch.dict(
                os.environ, {"JUNIT_DIR": directory, "GITHUB_STEP_SUMMARY": ""}
            ),
            mock.patch(
                "conformance.programs",
                return_value=[SUITE / (case + ".mojo") for case in cases],
            ),
            mock.patch("conformance.load_known", return_value={"area/known": "D-0003"}),
            mock.patch(
                "conformance.recorded", side_effect=[expected, expected, expected, None]
            ),
            mock.patch(
                "conformance.run_model",
                side_effect=[expected, mismatch, mismatch, expected],
            ),
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(check(["--no-build"]), 1)
            report = ET.parse(Path(directory) / "conformance.xml").getroot()
        self.assertEqual([case.get("name") for case in report], cases)
        self.assertEqual(len(report[0]), 0)
        self.assertIsNotNone(report[1].find("skipped"))
        self.assertIsNotNone(report[2].find("failure"))
        self.assertIsNotNone(report[3].find("failure"))


class Levels(unittest.TestCase):
    NOTED = "function instantiation failed: constraint failed: negative index"

    def test_the_same_result(self):
        r = Result("finished", ("1",))
        self.assertEqual(level_differences(r, r, "-O0"), [])

    def test_outcome_output_and_first_error_differ(self):
        ok = Result("finished", ("1",))
        found = level_differences(ok, Result("failed", ("1",)), "-O1")
        self.assertIn("outcome: finished at -O3, failed at -O1", found[0])
        self.assertIn("output", level_differences(ok, Result("finished", ()), "-O0")[0])
        a = Result("rejected", (), "x", "use of uninitialized value 'a'")
        b = Result("rejected", (), "x", "use of uninitialized value 'b'")
        self.assertIn("first error", level_differences(a, b, "-O2")[0])

    def test_a_missing_constraint_note_is_no_difference(self):
        self.assertTrue(same_first_error(self.NOTED, "function instantiation failed"))
        self.assertTrue(same_first_error("function instantiation failed", self.NOTED))
        bare = Result("rejected", (), None, "function instantiation failed")
        noted = Result("rejected", (), None, self.NOTED)
        self.assertEqual(level_differences(noted, bare, "-O0"), [])

    def test_two_constraint_notes_differ(self):
        other = "function instantiation failed: constraint failed: other"
        self.assertFalse(same_first_error(self.NOTED, other))
        self.assertFalse(same_first_error("function instantiation", self.NOTED))

    def test_a_failed_runs_detail_is_not_compared(self):
        a = Result("failed", ("before",), None, "index 3 is out of bounds")
        b = Result("failed", ("before",), None, "#0 0x7f18 PrintStackTrace")
        self.assertEqual(level_differences(a, b, "-O0"), [])


class Known(unittest.TestCase):
    LOG = "### D-0002: something\n"

    def test_valid(self):
        one = Excuses({}, {"a/b": "D-0002"})
        self.assertFalse(one.problems({"a/b"}, self.LOG))

    def test_missing_program_and_entry(self):
        found = Excuses({}, {"a/c": "D-0009"}).problems({"a/b"}, self.LOG)
        self.assertEqual(len(found), 2)


class Record(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.fake = str(Path(__file__).resolve().with_name("fake_mojo.py"))

    def program(self, name: str, text: str) -> Path:
        program = self.tmp / f"{name}.mojo"
        program.write_text(text)
        return program

    def run_command(
        self, command, program: Path, ruled: dict, mojo: str = ""
    ) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            code = command(["--mojo", mojo or self.fake, str(program)], ruled=ruled)
        return code, out.getvalue()

    def recorded(self, name: str, text: str, ruled: dict | None = None) -> dict:
        program = self.program(name, text)
        self.assertEqual(self.run_command(record, program, ruled or {})[0], 0)
        return json.loads(program.with_suffix(".json").read_text())

    def test_finished(self):
        data = self.recorded("ok", "# PRINT hello\n# PRINT 2\n")
        self.assertEqual(data["outcome"], "finished")
        self.assertEqual(data["stdout"], ["hello", "2"])

    def test_rejected_with_class(self):
        data = self.recorded("bad", "# REJECT\n")
        self.assertEqual(data["outcome"], "rejected")
        self.assertEqual(data["class"], "uninitializedUse")

    def test_only_gm_records_the_exit_status(self):
        self.assertNotIn("exit_code", self.recorded("ordinary", "# PRINT hello\n"))
        with mock.patch("conformance.GM", self.tmp):
            self.assertEqual(self.recorded("good", "# PRINT hello\n")["exit_code"], 0)
            self.assertEqual(self.recorded("bad", "# REJECT\n")["exit_code"], 1)

    def test_gm_does_not_record_an_exit_code_that_depends_on_optimization(self):
        program = self.program("drift", "# FAIL\n")
        results = [Result("failed", (), exit_code=status) for status in (1, 2)]
        with (
            mock.patch("conformance.GM", self.tmp),
            mock.patch("conformance.build_at", side_effect=results),
        ):
            code, out = self.run_command(record, program, {name_of(program): "D-0003"})
        self.assertEqual(code, 1)
        self.assertIn("exit: 1 at -O3, 2 at -O0", out)
        self.assertFalse(program.with_suffix(".json").exists())

    def test_failed(self):
        data = self.recorded("boom", "# PRINT before\n# FAIL\n")
        self.assertEqual(data["outcome"], "failed")
        self.assertEqual(data["stdout"], ["before"])

    def test_a_result_that_differs_at_O0_is_not_recorded(self):
        program = self.program("unstable", "# PRINT a\n# LEVEL -O0 garbage\n")
        code, out = self.run_command(record, program, {})
        self.assertEqual(code, 1)
        self.assertIn("output: ['a'] at -O3, ['a', 'garbage'] at -O0", out)
        self.assertFalse(program.with_suffix(".json").exists())

    def test_a_ruled_compiler_bug_is_recorded_at_O3(self):
        name = (self.tmp / "unstable").as_posix()
        text = "# PRINT a\n# LEVEL -O0 garbage\n"
        data = self.recorded("unstable", text, {name: "D-0003"})
        self.assertEqual(data["stdout"], ["a"])

    def test_the_assertion_line_at_O0_is_no_difference(self):
        data = self.recorded("assert", "# PRINT before\n# FAIL\n")
        self.assertEqual(data["stdout"], ["before"])

    def test_the_sweep_fails_on_a_difference_at_any_level(self):
        program = self.program("o1", "# PRINT a\n# LEVEL ASSERT=all b\n")
        code, out = self.run_command(levels, program, {})
        self.assertEqual(code, 1)
        self.assertIn("ASSERT=all: output: ['a'] at -O3, ['a', 'b'] at ASSERT=all", out)
        self.assertIn("1 programs at -O0, -O1, -O2, -O3, ASSERT=all", out)

    def test_the_sweep_lists_a_ruled_compiler_bug_and_passes(self):
        program = self.program("o2", "# PRINT a\n# LEVEL -O2 b\n")
        ruled = {(self.tmp / "o2").as_posix(): "D-0003"}
        code, out = self.run_command(levels, program, ruled)
        self.assertEqual(code, 0)
        self.assertIn("a compiler bug ruled in D-0003", out)
        self.assertIn("-O2: output", out)

    def test_the_sweep_reports_a_timeout_at_every_level(self):
        program = self.program("slow", "# PRINT a\n")
        real = conformance_compiler.run_compiler

        def slow(program, *args):
            if program.name == "smoke.mojo":
                return real(program, *args)
            raise subprocess.TimeoutExpired([self.fake, "build"], 1)

        with mock.patch("conformance_compiler.run_compiler", side_effect=slow):
            code, out = self.run_command(levels, program, {name_of(program): "D-1"})
        self.assertEqual(code, 1)
        self.assertIn("-O0: timed out", out)
        self.assertIn("1 could not be built", out)

    def test_a_build_with_no_compiler_error_is_never_compared(self):
        program = self.program("crash", "# PRINT a\n# CRASH -O1\n")
        code, out = self.run_command(levels, program, {name_of(program): "D-1"})
        self.assertEqual(code, 1)
        self.assertIn("-O1: build exit 139: Segmentation fault", out)
        for name, ruled in (("c0", False), ("c1", True)):
            program = self.program(name, "# CRASH -O0\n")
            named = {name_of(program): "D-0003"} if ruled else {}
            code, out = self.run_command(record, program, named)
            self.assertEqual(code, 1)
            self.assertIn("-O0: build exit 139", out)
            self.assertFalse(program.with_suffix(".json").exists())

    def test_record_refuses_a_ruled_program_whose_build_times_out(self):
        program = self.program("slow0", "# PRINT a\n")
        real = conformance_compiler.run_compiler

        def slow(program, mojo, patterns, flags=()):
            if "-O0" in flags:
                raise subprocess.TimeoutExpired([self.fake, "build"], 1)
            return real(program, mojo, patterns, flags)

        with mock.patch("conformance_compiler.run_compiler", side_effect=slow):
            code, out = self.run_command(record, program, {name_of(program): "D-0003"})
        self.assertEqual(code, 1)
        self.assertIn("-O0: timed out", out)
        self.assertFalse(program.with_suffix(".json").exists())

    def test_a_broken_wrapper_compares_nothing(self):
        broken = self.tmp / "broken"
        broken.write_text("#!/bin/sh\necho 'mojo: not found' >&2\nexit 127\n")
        broken.chmod(0o755)
        program = self.program("fine", "# PRINT a\n")
        for command in (levels, record):
            code, out = self.run_command(command, program, {}, str(broken))
            self.assertEqual(code, 2)
            self.assertIn("does not build and run a trivial program", out)
            code, out = self.run_command(command, program, {}, str(self.tmp / "none"))
            self.assertEqual(code, 2)

    def test_a_wrapper_that_rejects_everything_compares_nothing(self):
        rejecting = self.tmp / "rejecting"
        rejecting.write_text(
            "#!/bin/sh\necho \"x.mojo:1:1: error: unable to locate module 'std'\" >&2\n"
            "exit 1\n"
        )
        rejecting.chmod(0o755)
        program = self.program("fine", "# PRINT a\n")
        for command in (levels, record):
            code, out = self.run_command(command, program, {}, str(rejecting))
            self.assertEqual(code, 2)
            self.assertIn("does not build and run a trivial program", out)

    def test_arguments_that_are_not_programs_are_refused(self):
        program = self.program("fine", "# PRINT a\n")
        for args in (
            [str(self.tmp / "nosuch.mojo")],
            [str(program), "--bogus"],
            [str(program), "--jobs", "2"],
        ):
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(record(["--mojo", self.fake, *args], ruled={}), 2)
        with redirect_stdout(io.StringIO()):
            self.assertEqual(
                levels(["--mojo", self.fake, str(program), "--jobs", "2"], ruled={}), 0
            )

    def test_the_excuse_rule_reads_known_compiler_bugs_and_the_log(self):
        text = "# PRINT a\n# LEVEL -O0 garbage\n"
        known, unentried, bug_only, bad_bug, unnamed = (
            self.program(n, text) for n in ("k", "u", "b", "x", "n")
        )
        (self.tmp / "known.json").write_text(
            json.dumps(
                {"known": {name_of(known): "D-0003", name_of(unentried): "D-0099"}}
            )
        )
        # A bug that shows only below -O3 names its program in
        # compiler-bugs.json alone: the model agrees with the -O3 result.
        bugs = [
            {"decision_log": "D-0010", "suite_programs": [name_of(bug_only)]},
            {"decision_log": "D-0042", "suite_programs": [name_of(bad_bug)]},
            {"decision_log": None, "suite_programs": [name_of(unnamed)]},
        ]
        (self.tmp / "bugs.json").write_text(json.dumps({"bugs": bugs}))
        (self.tmp / "log.md").write_text("### D-0003: one\n### D-0010: two\nD-0042\n")
        ruled = ruled_bugs(
            self.tmp / "known.json", self.tmp / "bugs.json", self.tmp / "log.md"
        )
        self.assertEqual(ruled, {name_of(known): "D-0003", name_of(bug_only): "D-0010"})
        for program, code in ((known, 0), (unentried, 1), (bug_only, 0), (bad_bug, 1)):
            self.assertEqual(self.run_command(record, program, ruled)[0], code)
            self.assertEqual(program.with_suffix(".json").exists(), code == 0)
            self.assertEqual(self.run_command(levels, program, ruled)[0], code)
        code, out = self.run_command(record, unnamed, ruled)
        self.assertEqual(code, 1)
        self.assertIn("no ruled compiler bug names the program", out)

    def test_the_suites_ruled_bugs_are_entries_of_the_log(self):
        ruled = ruled_bugs()
        self.assertEqual(ruled["structs/field_by_field_unset_nested"], "D-0003")
        self.assertTrue(set(ruled) <= {name_of(p) for p in programs()})

    def test_the_sweep_passes_when_every_level_agrees(self):
        program = self.program("stable", "# PRINT a\n# FAIL\n")
        code, out = self.run_command(levels, program, {})
        self.assertEqual(code, 0)
        self.assertIn("1 the same", out)


def load_tests(loader, tests, _pattern):
    """Runs the tests of GM, patterns and probe sweep with the
    runner's, under its hook."""
    import test_conformance_appendix
    import test_conformance_cases
    import test_conformance_claims
    import test_conformance_differ
    import test_conformance_gm
    import test_conformance_lists
    import test_conformance_nightly
    import test_conformance_patterns
    import test_conformance_rejections
    import test_conformance_statements
    import test_sweep

    tests.addTests(loader.loadTestsFromModule(test_conformance_appendix))
    tests.addTests(loader.loadTestsFromModule(test_conformance_cases))
    tests.addTests(loader.loadTestsFromModule(test_conformance_claims))
    tests.addTests(loader.loadTestsFromModule(test_conformance_nightly))
    tests.addTests(loader.loadTestsFromModule(test_conformance_differ))
    tests.addTests(loader.loadTestsFromModule(test_conformance_gm))
    tests.addTests(loader.loadTestsFromModule(test_conformance_lists))
    tests.addTests(loader.loadTestsFromModule(test_conformance_patterns))
    tests.addTests(loader.loadTestsFromModule(test_conformance_rejections))
    tests.addTests(loader.loadTestsFromModule(test_conformance_statements))
    tests.addTests(loader.loadTestsFromModule(test_sweep))
    return tests


if __name__ == "__main__":
    unittest.main()
