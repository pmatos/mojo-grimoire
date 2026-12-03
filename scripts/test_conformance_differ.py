"""Tests of the differential run, scripts/conformance_differ.py, against
scripts/fake_model.py and scripts/fake_mojo.py. Run under
scripts/test_conformance.py, whose hook runs them."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from conformance import compare, load_patterns
from conformance_differ import differ, normalized, options

HERE = Path(__file__).resolve().parent


class Differ(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.suite = self.tmp / "suite"
        (self.suite / "known").mkdir(parents=True)

    def run_differ(self, *extra: str, ruled: dict | None = None) -> tuple[int, str]:
        args = ["--mojo", str(HERE / "fake_mojo.py"), "--seed", "0", "--count", "3"]
        args += ["--out", str(self.tmp / "out"), *extra]
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            code = differ(
                args,
                HERE / "fake_model.py",
                ruled or {},
                load_patterns(),
                compare,
                self.suite,
            )
        return code, out.getvalue()

    def test_a_disagreement_is_shrunk_and_written(self):
        code, out = self.run_differ()
        self.assertEqual(code, 1)
        self.assertIn("3 generated programs: 2 agree, 0 known, 1 disagree", out)
        self.assertIn("full_1: output: expected ['x'], model [] (the same at -O0)", out)
        shrunk = (self.tmp / "out" / "full_1.min.mojo").read_text()
        self.assertEqual(shrunk, 'print("x")\n')
        report = (self.tmp / "out" / "full_1.txt").read_text()
        self.assertIn("output: expected ['x'], model []", report)
        self.assertIn("-O0: the same at -O0", report)

    def test_a_disagreement_a_ruled_bug_names_is_only_listed(self):
        (self.suite / "known" / "print_x.mojo").write_text('# a bug\nprint("x")\n')
        code, out = self.run_differ(ruled={"known/print_x": "D-0001"})
        self.assertEqual(code, 0)
        self.assertIn("full_1: a known disagreement, D-0001", out)
        self.assertFalse((self.tmp / "out").exists())

    def test_options(self):
        opts = options(["--mojo", "m", "--seed", "3", "--count", "2", "--rejected"])
        self.assertEqual((opts["seed"], opts["count"], opts["rejected"]), (3, 2, True))
        self.assertFalse(opts["variants"])
        self.assertTrue(
            options(["--mojo", "m", "--seed", "3", "--count", "2", "--variants"])[
                "variants"
            ]
        )
        self.assertEqual((opts["fragment"], opts["jobs"]), ("full", 4))
        for bad in (["--seed", "3", "--count", "2"], ["--mojo", "m", "--seed", "x"]):
            with self.assertRaises(ValueError):
                options(bad)

    def test_a_bad_command_line_exits_with_2(self):
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            code = differ(
                ["--seed", "1"], HERE / "fake_model.py", {}, [], compare, self.suite
            )
        self.assertEqual(code, 2)

    def test_normalized_drops_comments_and_blank_lines(self):
        self.assertEqual(normalized("# c\n\nx = 1  # one\n"), "x = 1")


if __name__ == "__main__":
    unittest.main()
