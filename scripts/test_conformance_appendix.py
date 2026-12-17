"""Tests for scripts/conformance_appendix.py."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_appendix as appendix
from conformance_compiler import Result

MAIN = "def main():\n    print(1)\n"


def finished(*lines):
    return Result("finished", lines)


def rejected(error_class, detail="error"):
    return Result("rejected", (), error_class, detail)


class Appendix(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ("entries", "companions"):
            (self.root / name).mkdir()
        self.compiler = {}
        self.model = finished("1")
        self.binary = self.root / "model"
        self.binary.touch()

    def entry(self, name, *examples, text="Text."):
        path = self.root / "entries" / f"{name}.md"
        path.write_text(f"# {name}\n\n" + "".join(f"```\n{e}```\n" for e in examples))
        with path.open("a") as f:
            f.write(text)

    def companion(self, name, program):
        (self.root / "companions" / f"{name}.mojo").write_text(program)

    def build_at(self, _path, mojo, _patterns, level):
        found = self.compiler[mojo]
        if isinstance(found, list):
            found = found.pop(0)
        return found[bool(level)] if isinstance(found, tuple) else found

    def run_tool(self, *args):
        out = io.StringIO()
        with (
            mock.patch.multiple(
                appendix,
                ROOT=self.root,
                ENTRIES=self.root / "entries",
                COMPANIONS=self.root / "companions",
                build_at=self.build_at,
                run_model=lambda *_: self.model,
                wrapper_problem=lambda mojo: None if mojo != "bad" else "no compiler",
            ),
            redirect_stdout(out),
            redirect_stderr(out),
        ):
            args = ["--new", "new", "--model", str(self.binary), *args]
            return appendix.main(args), out.getvalue()

    def test_an_example_that_still_differs_is_not_listed(self):
        self.entry("1-a", MAIN)
        self.compiler = {"new": finished("2")}
        self.assertEqual(self.run_tool(), (0, "\n1 examples: the model agrees on 0\n"))

    def test_an_example_on_which_the_model_agrees_fails(self):
        self.entry("1-a", MAIN)
        self.compiler = {"new": finished("1")}
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("entries/1-a.md, example 1\nthe model agrees: finished: '1'", out)

    def test_a_difference_at_one_level_is_one(self):
        self.entry("1-a", MAIN)
        self.compiler = {"new": (finished("1"), finished("2"))}
        self.assertEqual(self.run_tool()[0], 0)

    def test_a_rejection_without_a_class_differs(self):
        self.entry("1-a", MAIN)
        self.model = rejected("duplicate")
        self.compiler = {"new": rejected(None)}
        self.assertEqual(self.run_tool()[0], 0)

    def test_a_crash_counts_only_for_an_entry_about_one(self):
        self.compiler = {"new": Result("error", (), None, "build exit -11")}
        self.entry("1-a", MAIN)
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("the compiler gave no result: build exit -11", out)
        self.entry("1-a", MAIN, text="The compiler crashes.")
        self.assertEqual(self.run_tool()[0], 0)
        self.compiler = {"new": Result("error", (), None, "timed out: mojo")}
        self.assertEqual(self.run_tool()[0], 1)

    def test_a_model_that_gives_no_result_fails(self):
        self.entry("1-a", MAIN)
        self.compiler = {"new": finished("2")}
        self.model = Result("error", (), None, "exit 1", 1)
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("the model gave no result: exit 1", out)
        self.binary.unlink()
        self.assertEqual(self.run_tool()[0], 2)

    def test_syntax_errors_on_the_same_line_agree(self):
        self.entry("1-a", MAIN)
        self.model = Result("error", (), None, "syntax error: line 2: no", 3)
        self.compiler = {"new": rejected(None)}
        for problem, code in ((None, 1), ("line 1", 0)):
            with mock.patch.multiple(
                appendix,
                compiled=lambda *_: {"line": 2, "diagnostic": "no"},
                case_problem=lambda *_, problem=problem: problem,
            ):
                self.assertEqual(self.run_tool()[0], code)
        for other in (finished("2"), rejected("unknownAttribute")):
            self.compiler = {"new": other}
            self.assertEqual(self.run_tool()[0], 0)

    def test_a_result_that_differs_from_run_to_run_is_no_change(self):
        self.entry("1-a", MAIN)
        self.compiler = {
            "new": finished("3"),
            "old": [finished(x) for x in "4567"],
        }
        code, out = self.run_tool("--old", "old")
        self.assertEqual(code, 0)
        self.assertIn("the compiler changed 0", out)
        self.assertIn("example 1: the old compiler's result differs from run", out)

    def test_a_changed_result_is_listed_with_both(self):
        self.entry("1-a", MAIN)
        self.compiler = {"new": finished("3"), "old": (finished("3"), finished("2"))}
        code, out = self.run_tool("--old", "old")
        self.assertEqual(code, 0)
        self.assertIn(
            "  old: finished: '3'\n  at -O0: finished: '2'\n"
            "  new: finished: '3'\n  model: finished: '1'",
            out,
        )
        self.assertIn("agrees on 0, and the compiler changed 1", out)

    def test_an_incomplete_example_needs_a_companion(self):
        self.entry("1-a", "    x = 1  # an Int\n", MAIN)
        self.compiler = {"new": finished("2")}
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("example 1: no `main`, so it needs 1-a.mojo", out)
        self.companion("1-a", "def main():\n    var x = 0\n    x = 1\n")
        self.assertEqual(self.run_tool()[0], 0)

    def test_an_ellipsis_needs_a_companion(self):
        self.entry("1-a", "struct C: ...  # prints\n\n" + MAIN)
        self.compiler = {"new": finished("2")}
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("example 1: has an ellipsis, so it needs 1-a.mojo", out)

    def test_an_unknown_name_needs_a_companion_unless_the_entry_is_about_it(self):
        self.entry("1-a", MAIN, MAIN)
        self.compiler = {"new": rejected("unknownVariable", "unknown declaration 'S'")}
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("example 2: unknown declaration 'S'; it needs 1-a.2.mojo", out)
        self.entry("1-a", MAIN, MAIN, text="It is `unknownVariable`.")
        self.assertEqual(self.run_tool()[0], 0)

    def test_a_companion_has_the_lines_of_its_example(self):
        self.entry("1-a", "def f(): ...\nf()  # runs\n")
        self.companion("1-a", "def f():\n    pass\n\ndef main():\n    f()\n")
        self.companion("2-b", MAIN)
        self.compiler = {"new": finished("2")}
        code, out = self.run_tool()
        self.assertEqual(code, 1)
        self.assertIn("companions/2-b.mojo: no such example", out)
        self.assertNotIn("1-a.mojo", out)
        self.companion("1-a", "def main():\n    f()\n\ndef f():\n    pass\n")
        self.assertIn("1-a.mojo lacks the line 'f()'", self.run_tool()[1])

    def test_one_entry_can_be_run_alone(self):
        self.entry("1-a", MAIN)
        self.entry("2-b", MAIN)
        self.companion("3-c", MAIN)
        self.compiler = {"new": finished("2")}
        code, out = self.run_tool(str(self.root / "entries" / "2-b.md"))
        self.assertEqual((code, out), (0, "\n1 examples: the model agrees on 0\n"))

    def test_bad_arguments_run_nothing(self):
        self.assertEqual(self.run_tool("--old", "bad"), (2, "no compiler\n"))
        self.assertEqual(self.run_tool("--jobs", "x")[0], 2)
        self.assertEqual(self.run_tool("nowhere.md")[0], 2)


if __name__ == "__main__":
    unittest.main()
