"""Agreement on all GM programs under scripts/conformance.py gm."""

import io
import json
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

from conformance import main, model_result, run_model


class GateModel(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(mock.patch("conformance.GM", self.root))

    def case(self, name, outcome="finished", code=0, output=(), cls=None):
        program = self.root / (name + ".mojo")
        program.write_text("def main():\n    pass\n")
        data = {"outcome": outcome, "class": cls, "stdout": output, "exit_code": code}
        program.with_suffix(".json").write_text(json.dumps(data))

    def report(self, **runs):
        def simulate(program, **kwargs):
            result = runs[program.stem]
            if isinstance(result, Exception):
                raise result
            return result

        stream = io.StringIO()
        with (
            redirect_stdout(stream),
            redirect_stderr(stream),
            mock.patch("conformance.run_model", side_effect=simulate),
            mock.patch("conformance.load_known", side_effect=AssertionError),
            mock.patch("conformance.load_behind", side_effect=AssertionError),
            mock.patch("conformance.ruled_bugs", side_effect=AssertionError),
        ):
            status = main(["gm", "--no-build"])
        return status, stream.getvalue()

    def test_empty_set_is_not_success(self):
        self.assertEqual(self.report()[0], 2)

    def test_exact_agreements(self):
        self.case("ok", output=["answer"])
        self.case("reject", "rejected", 1, cls="typeMismatch")
        code, report = self.report(
            ok=model_result(0, "answer\n", ""),
            reject=model_result(1, "", "rejected: typeMismatch in main\n"),
        )
        self.assertEqual(code, 0)
        self.assertIn("2/2 agree", report)

    def test_every_miss_stays_in_the_denominator(self):
        self.case("unclassified", "rejected", 1)
        self.case("status", "failed", 1)
        self.case("unread")
        self.case("timeout")
        self.case("wrong", output=["right"])
        (self.root / "missing.mojo").touch()
        code, report = self.report(
            unclassified=model_result(1, "", "rejected: typeMismatch in main\n"),
            status=model_result(2, "", "run-time error: indexOutOfBounds\n"),
            unread=model_result(3, "", "syntax error: early\n"),
            timeout=subprocess.TimeoutExpired(["model"], 2),
            wrong=model_result(0, "wrong\n", ""),
        )
        self.assertEqual(code, 1)
        self.assertIn("0/6 agree", report)
        for why in (
            "no class",
            "exit",
            "syntax error",
            "timed out",
            "output",
            "missing",
        ):
            self.assertIn(why, report)

    def test_incomplete_pairs_and_bad_records_stay_visible(self):
        self.case("orphan")
        (self.root / "orphan.mojo").unlink()
        for name, data in {
            "missing_code": {"outcome": "finished", "stdout": []},
            "bad_shape": [],
            "bad_output": {"outcome": "finished", "stdout": None, "exit_code": 0},
            "string_output": {"outcome": "finished", "stdout": "a", "exit_code": 0},
            "missing_output": {"outcome": "finished", "exit_code": 0},
        }.items():
            (self.root / (name + ".mojo")).touch()
            (self.root / (name + ".json")).write_text(json.dumps(data))
        self.case("valid")
        code, report = self.report(valid=model_result(0, "", ""))
        self.assertEqual(code, 1)
        self.assertIn("1/7 agree", report)
        self.assertIn("orphan: missing source", report)
        self.assertIn("missing_code: no exit code", report)

    def test_extra_output_on_a_rejection_counts_only_for_gm(self):
        self.case("reject", "rejected", 1, cls="typeMismatch")
        run = subprocess.CompletedProcess(
            [], 1, b"unexpected\n", b"rejected: typeMismatch in main\n"
        )
        output = io.StringIO()
        with (
            mock.patch("conformance.subprocess.run", return_value=run),
            redirect_stdout(output),
            redirect_stderr(output),
        ):
            self.assertEqual(run_model(self.root / "reject.mojo").stdout, ())
            self.assertEqual(main(["gm", "--no-build"]), 1)
        self.assertIn("unexpected", output.getvalue())

    def test_invalid_args_and_failed_build_do_not_run_the_model(self):
        self.case("ok")
        with (
            mock.patch("conformance.run_model", side_effect=AssertionError),
            mock.patch(
                "conformance.subprocess.run",
                return_value=subprocess.CompletedProcess([], 17),
            ) as build,
            redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(main(["gm", "--allow-unrecorded"]), 2)
            build.assert_not_called()
            self.assertEqual(main(["gm"]), 17)
            self.assertEqual(Path(build.call_args.args[0][0]).name, "build-lean.sh")
