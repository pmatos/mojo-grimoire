"""Tests for scripts/conformance_claims.py."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_claims as claims

HERE = Path(__file__).parent
MODULE = """import A

/-! `parse` in prose. -/

namespace T

open MojoGrimoire.Core
  MojoGrimoire.Parse

private def ok (s : String) := (parseSubset s).isOk && s'.parse

-- The compiler prints `1`.
#guard ok "a"
#guard (parse "b"
  |>.isOk)

-- parse nothing
"""


class Traced(unittest.TestCase):
    def test_calls_and_guards_are_traced(self):
        copy = claims.traced(MODULE)
        self.assertTrue(copy.startswith("import MojoGrimoire.Parse.Subset\nimport A"))
        self.assertIn("`parse` in prose", copy)
        self.assertIn("(traced_parseSubset s).isOk && s'.parse", copy)
        self.assertIn('@@GUARD 13@@" fun _ => true\n#guard ok "a"', copy)
        self.assertIn('@@GUARD 14@@" fun _ => true\n#guard (traced_parse "b"', copy)
        self.assertIn("-- parse nothing", copy)
        self.assertLess(
            copy.index("  MojoGrimoire.Parse\n"), copy.index("def traced_parse ")
        )

    def test_a_module_that_opens_nothing_is_unchanged(self):
        self.assertEqual(
            claims.traced("import A\n#guard true"), "import A\n#guard true"
        )

    def test_programs_belong_to_the_guard_before_them(self):
        trace = (
            "@@PROGRAM@@\nx\n@@END@@\n@@GUARD 7@@\n@@PROGRAM@@\na\n\nb\n@@END@@\n"
            "@@PROGRAM@@\na\n\nb\n@@END@@\n@@GUARD 9@@\n@@PROGRAM@@\n\n@@END@@\n"
        )
        self.assertEqual(claims.programs_in(trace), [(0, "x"), (7, "a\n\nb"), (9, "")])

    def test_a_claim_is_the_comment_above_the_guard(self):
        comment = "-- The compiler prints `1`."
        self.assertEqual(claims.claim(MODULE, 13), (comment, '#guard ok "a"'))
        self.assertEqual(
            claims.claim(MODULE, 14), (comment, '#guard (parse "b"\n  |>.isOk)')
        )
        self.assertEqual(claims.claim("\n#guard x", 2), ("", "#guard x"))

    def test_results_leave_out_what_differs_between_builds(self):
        crash = claims.Result("error", (), None, "build exit -11: #1 0x7f")
        self.assertEqual(claims.shown(crash), "error: build exit -11")
        abort = claims.Result(
            "failed", ("ABORT: a/alloc.mojo:10:2: x",), None, "#0 0x1"
        )
        self.assertEqual(claims.shown(abort), "failed: 'ABORT: a/alloc.mojo: x'")


class Compare(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.module = self.root / "T.lean"
        self.module.write_text(MODULE)
        self.old = self.mojo("old", "s/NEW/PRINT/")
        self.new = self.mojo("new", "s/OLD/PRINT/")

    def mojo(self, name, edit):
        """A compiler that reads the program after the edit."""
        path = self.root / name
        path.write_text(
            f'#!/bin/sh\nsed "{edit}" "$2" > "$2.mojo"\n'
            f'exec python3 "{HERE / "fake_mojo.py"}" build "$2.mojo" -o "$4"\n'
        )
        path.chmod(0o755)
        return str(path)

    def compare(self, programs, old=None, new=None, more=()):
        out = io.StringIO()
        lean = programs if callable(programs) else lambda _module: "".join(programs)
        with (
            mock.patch.multiple(claims, run_lean=lean, TESTS=self.root, ROOT=self.root),
            redirect_stdout(out),
            redirect_stderr(out),
        ):
            args = ["--old", old or self.old, "--new", new or self.new]
            return claims.main([*args, *more, str(self.module)]), out.getvalue()

    def test_lists_changed_programs_under_their_claims(self):
        keep = self.root / "kept"
        code, out = self.compare(
            [
                "@@GUARD 13@@\n@@PROGRAM@@\n# OLD 1\n@@END@@\n",
                "@@GUARD 14@@\n@@PROGRAM@@\n# PRINT 2\n@@END@@\n",
            ],
            more=("--keep", str(keep)),
        )
        self.assertEqual(code, 0)
        self.assertIn(
            '=== T.lean\n-- The compiler prints `1`.\nline 13: #guard ok "a"', out
        )
        self.assertIn("  old: finished\n  new: finished: '1'", out)
        self.assertNotIn("line 14", out)
        self.assertIn("1 comments that name the compiler", out)
        self.assertIn("2 programs of 1 modules compared", out)
        self.assertEqual([p.name for p in keep.iterdir()], ["T_13_0.mojo"])

    def test_counts_the_changes_that_no_claim_covers(self):
        self.module.write_text(MODULE.replace("The compiler prints", "It prints"))
        trace = "@@GUARD 13@@\n@@PROGRAM@@\n# OLD 1\n@@END@@\n"
        out = self.compare([trace])[1]
        self.assertIn("0 comments that name the compiler", out)
        self.assertIn("does not name the compiler:\nT.lean: 1", out)

    def test_names_a_module_that_claims_and_parses_nothing(self):
        code, out = self.compare(["@@GUARD 13@@\n"])
        self.assertEqual(code, 0)
        self.assertIn("parse nothing:\nT.lean", out)

    def test_a_module_that_lean_rejects_fails(self):
        def reject(_module):
            raise ValueError("Lean rejects the traced copy")

        code, out = self.compare(reject)
        self.assertEqual(code, 1)
        self.assertIn("not traced: T.lean: Lean rejects", out)

    def test_a_broken_wrapper_or_argument_compares_nothing(self):
        self.assertEqual(self.compare([], new="/bin/false")[0], 2)
        with redirect_stderr(io.StringIO()):
            self.assertEqual(claims.main(["--old", self.old]), 2)
            self.assertEqual(
                claims.main(["--old", self.old, "--new", self.new, "x"]), 2
            )


if __name__ == "__main__":
    unittest.main()
