"""Tests for scripts/conformance_claims.py."""

import io
import os
import resource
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
/-- info: 1 -/
#guard_msgs in #eval 1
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
        self.assertIn("/-- info: 1 -/\n#guard_msgs in", copy)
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
        self.assertEqual(
            claims.shown(abort), "failed: 'ABORT: a/alloc.mojo: x': exit None"
        )
        one, crash = (claims.Result("failed", (), None, "x", n) for n in (1, -11))
        self.assertNotEqual(claims.shown(one), claims.shown(crash))


class Collected(unittest.TestCase):
    """The programs that a fake `lake` prints for the modules of a tree."""

    LAKE = """#!/bin/sh
for copy; do :; done
grep -q broken "$copy" && echo "T.lean:1: error: no" && exit 1
grep -q slow "$copy" && exec sleep 60
[ -n "$GH_TOKEN" ] && exit 1
case "$*" in *" -o "*) for out; do [ "$last" = -o ] && touch "$out"; last="$out"; done;; esac
echo "$copy" >> "$LOG"
printf '@@GUARD 2@@\\n@@PROGRAM@@\\na\\r\\nb\\n@@END@@\\n' >&2
"""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        lake = self.root / "lake"
        lake.write_text(self.LAKE)
        lake.chmod(0o755)
        self.log = self.root / "log"
        path = f"{self.root}:{os.environ['PATH']}"
        env = {"PATH": path, "LOG": str(self.log), "GH_TOKEN": "x"}
        for patch in (
            mock.patch.multiple(claims, TESTS=self.root, LEAN=self.root),
            mock.patch.dict(os.environ, env),
        ):
            patch.start()
            self.addCleanup(patch.stop)

    def module(self, name, text):
        path = self.root / f"{name}.lean"
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
        return path

    def test_a_program_keeps_its_line_ends_and_its_guard(self):
        module = self.module("T", "open MojoGrimoire.Parse\n#guard parse x")
        self.assertEqual(claims.collect([module], 1), ({"a\r\nb": [(module, 2)]}, {}))

    def test_a_helper_is_traced_before_the_module_that_imports_it(self):
        self.module("P/H", "open MojoGrimoire.Parse\ndef ok := parse x")
        module = self.module("T", "import MojoGrimoireTest.P.H\nopen A\n#guard ok")
        homes, broken = claims.collect([module], 1)
        self.assertEqual((list(homes), broken), (["a\r\nb"], {}))
        order = [x.split("TracedTest/")[1] for x in self.log.read_text().split()]
        self.assertEqual(order, ["P/H.lean", "T.lean"])
        self.assertIn(
            "import TracedTest.P.H\nopen A", claims.traced(module.read_text())
        )

    def test_a_module_that_parses_nothing_is_not_run(self):
        for text in (
            "open MojoGrimoire.Parse\n-- parse\n",
            'open A\ndef s := " parse "\n',
        ):
            module = self.module("T", text + "#guard true")
            self.assertEqual(claims.collect([module], 1), ({}, {}))
        self.assertFalse(self.log.exists())

    def test_a_module_that_lean_rejects_or_never_ends_is_broken(self):
        bad = self.module("B", "open MojoGrimoire.Parse\n#guard parse broken")
        slow = self.module("S", "open MojoGrimoire.Parse\n#guard parse slow")
        with mock.patch.object(claims, "LEAN_TIMEOUT", 1):
            homes, broken = claims.collect([bad, slow], 2)
        self.assertEqual(homes, {})
        self.assertIn("T.lean:1: error: no", broken[bad])
        self.assertIn("does not end in time", broken[slow])

    def test_a_module_whose_helper_fails_is_broken(self):
        self.module("H", "open MojoGrimoire.Parse\ndef broken := parse x")
        module = self.module("T", "import MojoGrimoireTest.H\nopen A\n#guard broken")
        homes, broken = claims.collect([module], 1)
        self.assertEqual((homes, list(broken)), ({}, [module]))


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
            "#!/bin/sh\nwhile [ $# -gt 3 ]; do shift; done\n"
            f'sed "{edit}" "$1" > "$1.mojo"\n'
            f'exec python3 "{HERE / "fake_mojo.py"}" build "$1.mojo" -o "$3"\n'
        )
        path.chmod(0o755)
        return str(path)

    def compare(self, programs, old=None, new=None, more=()):
        out = io.StringIO()
        lean = programs if callable(programs) else lambda *_: "".join(programs)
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
        self.assertIn("1 comments to check, the first 1 name the compiler", out)
        self.assertIn("2 programs, 0 of them too slow", out)
        self.assertEqual([p.name for p in keep.iterdir()], ["T_13_0.mojo"])

    def test_a_comment_that_names_no_compiler_comes_last(self):
        self.module.write_text(
            "open MojoGrimoire.Parse\n-- Rejected.\n#guard parse x\n-- The pin prints `1`.\n#guard parse y\n"
        )
        row = "@@GUARD {}@@\n@@PROGRAM@@\n# OLD {}\n@@END@@\n"
        out = self.compare([row.format(3, 3), row.format(5, 5)])[1]
        self.assertLess(out.index("-- The pin prints"), out.index("-- Rejected."))
        self.assertIn("2 comments to check, the first 1 name the compiler", out)

    def test_names_the_guards_that_ran_no_program(self):
        one = "@@GUARD 13@@\n@@PROGRAM@@\n# PRINT 1\n@@END@@\n@@GUARD 14@@\n"
        for trace, lines in (
            (one, "T.lean: 14\n"),
            ("@@GUARD 13@@\n", "T.lean: all\n"),
        ):
            code, out = self.compare([trace])
            self.assertEqual(code, 0)
            self.assertIn("whose programs did not run:\n" + lines, out)
        self.module.write_text(MODULE.replace("The compiler prints", "It prints"))
        self.assertNotIn("did not run", self.compare([one])[1])

    def test_a_program_too_slow_for_both_is_not_compared(self):
        slow = claims.Result("error", (), None, "timed out: program")
        trace = "@@GUARD 13@@\n@@PROGRAM@@\n# PRINT 1\n@@END@@\n@@GUARD 14@@\n"
        with mock.patch.object(claims, "build_at", lambda *_: slow):
            code, out = self.compare([trace])
        self.assertEqual(code, 0)
        self.assertIn("1 programs, 1 of them too slow for both compilers", out)
        self.assertIn("T.lean: all", out)

    def test_a_program_cannot_take_all_the_memory(self):
        seen = []

        def build_at(*_):
            seen.append(resource.getrlimit(resource.RLIMIT_AS)[0])
            return claims.Result("finished", ())

        before = resource.getrlimit(resource.RLIMIT_AS)
        with mock.patch.object(claims, "build_at", build_at):
            self.compare(["@@GUARD 13@@\n@@PROGRAM@@\nx\n@@END@@\n"])
        self.assertEqual(seen, [claims.MEMORY] * 2)
        self.assertEqual(resource.getrlimit(resource.RLIMIT_AS), before)

    def test_a_module_that_lean_rejects_fails(self):
        def reject(*_):
            raise ValueError("Lean rejects the traced copy")

        code, out = self.compare(reject)
        self.assertEqual(code, 1)
        self.assertIn("not traced: T.lean: Lean rejects", out)
        self.assertNotIn("did not run", out)

    def test_a_broken_wrapper_or_argument_compares_nothing(self):
        self.assertEqual(self.compare([], new="/bin/false")[0], 2)
        self.assertEqual(self.compare([], old="/bin/false")[0], 2)
        more = ("--keep", str(self.root))
        self.assertIn("is not empty", self.compare([], more=more)[1])
        with redirect_stderr(io.StringIO()):
            self.assertEqual(claims.main(["--old", self.old]), 2)
            self.assertEqual(
                claims.main(["--old", self.old, "--new", self.new, "x"]), 2
            )


if __name__ == "__main__":
    unittest.main()
